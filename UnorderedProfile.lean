import FeasibleTemplate

namespace UnorderedProfile

/-- Enumerate all maps from a labeled set of r elements to n elements. -/
def tuples (n : Nat) : (r : Nat) → List (Fin r → Fin n)
  | 0 => [fun i => Fin.elim0 i]
  | r+1 => (List.finRange n).flatMap fun x =>
      (tuples n r).map fun f => Fin.cases x f

theorem mem_tuples {n r : Nat} (f : Fin r → Fin n) : f ∈ tuples n r := by
  induction r with
  | zero =>
    show f ∈ [fun i => Fin.elim0 i]
    simp only [List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    unfold tuples
    refine List.mem_flatMap.mpr ⟨f 0,List.mem_finRange _,List.mem_map.mpr
      ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

noncomputable def vertexSet {n r : Nat} (f : Fin r → Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun v => decide (∃ i, f i = v)

theorem mem_vertexSet {n r : Nat} (f : Fin r → Fin n) (x : Fin n) :
    x ∈ vertexSet f ↔ ∃ i, f i = x := by
  classical
  simp [vertexSet]

theorem vertexSet_eq {n r : Nat} (f h : Fin r → Fin n)
    (e : ∀ x, (∃ i, f i = x) ↔ (∃ i, h i = x)) : vertexSet f = vertexSet h := by
  classical
  unfold vertexSet
  apply List.filter_congr
  intro x _
  simp [e x]

/-- Retain exactly one representative of each canonical vertex set. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::l => if a ∈ l then dedup l else a :: dedup l

theorem mem_dedup {α : Type} [DecidableEq α] (a : α) (l : List α) :
    a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons b l ih =>
    by_cases hb : b ∈ l
    · simp [dedup,hb,ih]
      exact fun eq => eq ▸ hb
    · simp [dedup,hb,ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) :
    (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons b l ih =>
    by_cases hb : b ∈ l <;> simp [dedup,hb,ih,mem_dedup]

noncomputable def candidates (n r : Nat) : List (List (Fin n)) :=
  dedup ((tuples n r).map vertexSet)

theorem candidates_nodup (n r : Nat) : (candidates n r).Nodup := nodup_dedup _

theorem mem_candidates {n r : Nat} (f : Fin r → Fin n) :
    vertexSet f ∈ candidates n r :=
  (mem_dedup _ _).mpr (List.mem_map.mpr ⟨f, mem_tuples f, rfl⟩)

theorem vertexSet_nodup {n r : Nat} (f : Fin r → Fin n) :
    (vertexSet f).Nodup := by
  classical
  unfold vertexSet
  exact List.Pairwise.filter _ (List.nodup_finRange n)

theorem length_vertexSet {n r : Nat} (f : Fin r → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : (vertexSet f).length = r := by
  have hn : (List.ofFn f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [List.getElem_ofFn, List.getElem_ofFn]
    intro eq
    have hij := congrArg Fin.val (inj _ _ eq)
    simp at hij
    omega
  have perm : (vertexSet f).Perm (List.ofFn f) :=
    (List.perm_ext_iff_of_nodup (vertexSet_nodup f) hn).mpr (fun v => by
      rw [mem_vertexSet,List.mem_ofFn])
  simpa using perm.length_eq

theorem canonical_clique_iff {n r : Nat} {g : Fin n → Fin n → Bool}
    (loopless : ∀ x, g x x = false) {s : List (Fin n)}
    (mem : s ∈ candidates n r) :
    (∃ f : Fin r → Fin n, vertexSet f = s ∧
      AnchoredCloning.OrderedClique (fun x y => g x y = true) f) ↔
    (s.length = r ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g x y = true) := by
  constructor
  · rintro ⟨f,rfl,hf⟩
    refine ⟨length_vertexSet f (fun i j eq => ?_),?_⟩
    · by_cases neq : i = j
      · exact neq
      ·
        have edge := hf i j neq
        rw [eq,loopless] at edge
        contradiction
    · intro x hx y hy ne
      obtain ⟨i,rfl⟩ := (mem_vertexSet _ _).mp hx
      obtain ⟨j,rfl⟩ := (mem_vertexSet _ _).mp hy
      exact hf i j (fun eq => ne (congrArg f eq))
  · rintro ⟨len,pair⟩
    obtain ⟨f,_,hf⟩ := List.mem_map.mp ((mem_dedup _ _).mp mem)
    let h : Fin r → Fin n := fun i => s.get (Fin.cast len.symm i)
    have covers (v : Fin n) : (∃ i, h i = v) ↔ v ∈ s := by
      rw [List.mem_iff_get]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨Fin.cast len.symm i,hi⟩
      · rintro ⟨i,hi⟩
        exact ⟨Fin.cast len i,hi⟩
    refine ⟨h, (vertexSet_eq h f (fun v => by rw [covers, ← mem_vertexSet, hf])).trans hf,?_⟩
    intro i j ne
    apply pair _ ((covers _).mp ⟨i,rfl⟩) _ ((covers _).mp ⟨j,rfl⟩)
    intro eq
    have distinct := vertexSet_nodup f
    rw [hf] at distinct
    have dp := List.pairwise_iff_getElem.mp distinct
    have hi : i.val < s.length := by rw [len]; exact i.isLt
    have hj : j.val < s.length := by rw [len]; exact j.isLt
    have hp : i.val ≠ j.val := fun e => ne (Fin.ext e)
    change s[i.val]'hi = s[j.val]'hj at eq
    by_cases lt : i.val < j.val
    · exact dp _ _ hi hj lt eq
    · exact dp _ _ hj hi (by omega) eq.symm

/-- Every canonical increasing list of r distinct vertices occurs. -/
theorem complete_candidates {n r : Nat} (s : List (Fin n)) (len : s.length = r)
    (canonical : s = (List.finRange n).filter (fun v => decide (v ∈ s))) :
    s ∈ candidates n r := by
  let h : Fin r → Fin n := fun i => s.get (Fin.cast len.symm i)
  have covers (v : Fin n) : (∃ i, h i = v) ↔ v ∈ s := by
    rw [List.mem_iff_get]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨Fin.cast len.symm i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨Fin.cast len i,hi⟩
  have eq : vertexSet h = s := by
    conv => rhs; rw [canonical]
    unfold vertexSet
    apply List.filter_congr
    intro v _
    simp [covers v]
  rw [← eq]
  exact mem_candidates h

/-- Count vertex subsets, not their ordered representations. -/
noncomputable def count {n : Nat} (r : Nat) (g : Fin n → Fin n → Bool) (v : Fin n) : Nat := by
  classical
  exact (candidates n r).countP (fun s => decide (v ∈ s ∧
    ∃ f : Fin r → Fin n, vertexSet f = s ∧
      AnchoredCloning.OrderedClique (fun x y => g x y = true) f))

theorem invariant {n r : Nat} (target : Fin n → Nat) :
    FeasibleTemplate.Invariant r (fun graph => ∀ v, count r graph v = target v) := by
  classical
  intro g h same
  have eq (v) : count r g v = count r h v := by
    unfold count
    apply List.countP_congr
    intro s _
    simp [same]
  simp only [eq]

theorem positive_of_clique {n r : Nat} {g : Fin n → Fin n → Bool}
    {f : Fin r → Fin n} (h : AnchoredCloning.OrderedClique (fun x y => g x y = true) f)
    (i : Fin r) : 0 < count r g (f i) := by
  classical
  unfold count
  apply List.countP_pos_iff.mpr
  exact ⟨vertexSet f,mem_candidates f,decide_eq_true (And.intro ((mem_vertexSet _ _).mpr ⟨i,rfl⟩) ⟨f,rfl,h⟩)⟩

theorem exact_profile {n r m : Nat} (hr : 2 ≤ r) (target : Fin n → Nat) :
    let U := fun v => decide (target v = 0)
    (∃ g : Fin n → Fin n → Bool,
      (∀ x, g x x = false) ∧ (∀ x y, g x y = g y x) ∧
      AnchoredCount.edgeCount g (List.finRange n) = m ∧
      (∀ v, count r g v = target v)) ↔
    (∃ h : Fin n → Fin n → Bool,
      AnchoredCount.edgeCount (AnchoredDelete.coreOnly h U) (List.finRange n) ≤ m ∧
      FeasibleTemplate.Certificate h U r m ∧
      (∀ v, count r (AnchoredDelete.coreOnly h U) v = target v)) := by
  dsimp only
  let U := fun v => decide (target v = 0)
  have valid (g : Fin n → Fin n → Bool) (h : ∀ v, count r g v = target v) :
      AnchoredNormalize.Free g U r := by
    intro f hf i
    have pos := positive_of_clique hf i
    have nz : target (f i) ≠ 0 := by rw [h] at pos; omega
    simp [U,nz]
  constructor
  · rintro ⟨g,gi,gs,ge,gc⟩
    exact (FeasibleTemplate.unanchored U r m hr _ (invariant target)).mp
      ⟨g,gi,gs,valid g gc,ge,gc⟩
  · intro hx
    obtain ⟨g,gi,gs,_,ge,gc⟩ := (FeasibleTemplate.unanchored U r m hr _ (invariant target)).mpr hx
    exact ⟨g,gi,gs,ge,gc⟩

#print axioms canonical_clique_iff
#print axioms complete_candidates
#print axioms exact_profile

end UnorderedProfile
