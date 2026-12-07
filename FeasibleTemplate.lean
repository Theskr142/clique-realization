import BlowupCount

namespace FeasibleTemplate

def SameCore {V : Type} (g h : V → V → Bool) (U : V → Bool) : Prop :=
  ∀ x y, U x = false → U y = false → g x y = h x y

def Feasible {n : Nat} (h : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (r m : Nat) : Prop :=
  ∃ g : Fin n → Fin n → Bool,
    (∀ x, g x x = false) ∧ (∀ x y, g x y = g y x) ∧
    SameCore g h U ∧ AnchoredNormalize.Free g U r ∧
    AnchoredCount.edgeCount g (List.finRange n) = m

noncomputable def Certificate {n : Nat} (h : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (r m : Nat) : Prop := by
  classical
  exact ∃ q < r, ∃ (adj : AnchoredTemplate.Types U q → AnchoredTemplate.Types U q → Bool)
      (p : Fin n → AnchoredTemplate.Types U q) (s : AnchoredTemplate.Types U q → Fin n)
      (ks : List (AnchoredTemplate.Types U q)),
    (∀ t, p (s t) = t) ∧ (∀ x, U x = AnchoredTemplate.marked (p x)) ∧
    (∀ t, adj t t = false) ∧ (∀ t u, adj t u = adj u t) ∧
    SameCore (fun x y => adj (p x) (p y)) h U ∧
    AnchoredNormalize.Free adj AnchoredTemplate.marked r ∧
    ks.Nodup ∧ (∀ t, t ∈ ks) ∧
    m ≤ BlowupCount.weight adj (BlowupCount.grouped ((List.finRange n).map p) ks)

private theorem unique_cover {V : Type} [DecidableEq V] (l : List V) :
    ∃ ks : List V, ks.Nodup ∧ ∀ t ∈ l, t ∈ ks := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨ks,hnd,hcover⟩ := ih
    by_cases h : a ∈ ks
    · exact ⟨ks,hnd,fun t ht => (List.mem_cons.mp ht).elim (fun e => e.symm ▸ h) (hcover t)⟩
    · refine ⟨a::ks,List.nodup_cons.mpr ⟨h,hnd⟩,?_⟩
      intro t ht
      exact (List.mem_cons.mp ht).imp_right (hcover t) |> List.mem_cons.mpr

private theorem coreBound {n : Nat} (adj : Fin n → Fin n → Bool) (U : Fin n → Bool) :
    AnchoredCount.edgeCount (AnchoredDelete.coreOnly adj U) (List.finRange n) ≤
      AnchoredCount.edgeCount adj (List.finRange n) := by
  have go (l : List (Fin n)) : AnchoredCount.edgeCount (AnchoredDelete.coreOnly adj U) l ≤
      AnchoredCount.edgeCount adj l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      have counts : l.countP (AnchoredDelete.coreOnly adj U a) ≤ l.countP (adj a) := by
        apply List.countP_mono_left
        intro b _ hb
        simp [AnchoredDelete.coreOnly] at hb
        exact hb.1.1
      exact Nat.add_le_add counts ih
  exact go _

private theorem core_only_eq {V : Type} {g h : V → V → Bool} {U : V → Bool}
    (hh : SameCore g h U) : AnchoredDelete.coreOnly g U = AnchoredDelete.coreOnly h U := by
  funext x y
  cases hx : U x <;> cases hy : U y <;> simp [AnchoredDelete.coreOnly,hx,hy,hh x y]

/-- A core-preserving graph of the requested size exists exactly when
the fixed core fits the budget and some bounded safe template can reach it. -/
theorem iff_certificate {n : Nat} (h : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (r m : Nat) (hr : 0 < r) :
    Feasible h U r m ↔
      AnchoredCount.edgeCount (AnchoredDelete.coreOnly h U) (List.finRange n) ≤ m ∧
      Certificate h U r m := by
  classical
  constructor
  · intro hf
    obtain ⟨g,gi,gs,gc,gf,ge⟩ := hf
    have hl : AnchoredCount.edgeCount (AnchoredDelete.coreOnly h U) (List.finRange n) ≤ m := by
      rw [← core_only_eq gc, ← ge]
      exact coreBound g U
    obtain ⟨out,hq,_⟩ := AnchoredNormalize.labeled g U hr gi gs gf
    obtain ⟨p,s,inv,marks,edges⟩ := AnchoredTemplate.compress out
    let adj := fun t u => out.graph (s t) (s u)
    have hd (t) : adj t t = false := out.irr _
    have hs (t u) : adj t u = adj u t := out.symm _ _
    have hf' : AnchoredNormalize.Free adj AnchoredTemplate.marked r :=
      (AnchoredTemplate.free_iff out.graph adj U AnchoredTemplate.marked p s r inv edges marks).mp out.free
    obtain ⟨ks,hks,hcover⟩ := unique_cover ((List.finRange n).map p)
    have totalcover (t) : t ∈ ks := by
      apply hcover
      exact List.mem_map.mpr ⟨s t,List.mem_finRange _,inv t⟩
    refine ⟨hl,out.q,hq,adj,p,s,ks,inv,marks,hd,hs,?_,hf',hks,totalcover,?_⟩
    · intro x y hx hy
      exact (edges x y).symm.trans ((out.unchanged _ _ hx hy).trans (gc _ _ hx hy))
    · have he : out.graph = fun x y => adj (p x) (p y) := funext (fun x => funext (edges x))
      rw [← BlowupCount.weighted_pullback adj p _ _ hks (fun t _ => totalcover t) hd hs, ← he,
        ← ge]
      exact out.edge
  · intro hh
    obtain ⟨hl,q,_,adj,p,s,ks,inv,marks,hd,hs,gc,hf,hks,totalcover,hm⟩ := hh
    let big := fun x y => adj (p x) (p y)
    have bigFree : AnchoredNormalize.Free big U r :=
      (AnchoredTemplate.free_iff big adj U AnchoredTemplate.marked p s r inv (fun _ _ => rfl) marks).mpr hf
    have bigHi : m ≤ AnchoredCount.edgeCount big (List.finRange n) := by
      rw [BlowupCount.weighted_pullback adj p _ _ hks (fun t _ => totalcover t) hd hs]
      exact hm
    have bigLo : AnchoredCount.edgeCount (AnchoredDelete.coreOnly big U) (List.finRange n) ≤ m := by
      rw [core_only_eq gc]
      exact hl
    obtain ⟨g,gi,gs,ge,_,keep,hg⟩ := AnchoredDelete.exactDeletion big U
      (fun x => hd (p x)) (fun x y => hs (p x) (p y)) bigFree m bigLo bigHi
    refine ⟨g,gi,gs,?_,?_,ge⟩
    · intro x y hx hy
      by_cases hxy : x = y
      · subst y
        exact (gi x).trans ((hd (p x)).symm.trans (gc x x hx hy))
      · exact (keep x y hx hy hxy).trans (gc x y hx hy)
    · exact fun f hcl i => bigFree f ((hg f).mp hcl) i

#print axioms iff_certificate

/-- Adjacency on the fixed core determines the whole clique relation as
soon as no clique of the prescribed size touches the outside. -/
theorem core_cliques {V : Type} {g h : V → V → Bool} {U : V → Bool} {r : Nat}
    (hc : SameCore g h U) (hf : AnchoredNormalize.Free g U r)
    (f : Fin r → V) :
    AnchoredCloning.OrderedClique (fun x y => g x y = true) f ↔
      AnchoredCloning.OrderedClique (fun x y => AnchoredDelete.coreOnly h U x y = true) f := by
  constructor
  · intro hg i j hij
    have he := hg i j hij
    have ci := hf f hg i
    have cj := hf f hg j
    change AnchoredDelete.coreOnly h U (f i) (f j) = true
    simpa [AnchoredDelete.coreOnly,ci,cj,← hc _ _ ci cj] using he
  · intro hk i j hij
    have he := hk i j hij
    change AnchoredDelete.coreOnly h U (f i) (f j) = true at he
    simp [AnchoredDelete.coreOnly] at he
    exact (hc _ _ he.1.2 he.2).trans he.1.1

def Invariant {n : Nat} (r : Nat) (check : (Fin n → Fin n → Bool) → Prop) : Prop :=
  ∀ g h, (∀ f : Fin r → Fin n,
    AnchoredCloning.OrderedClique (fun x y => g x y = true) f ↔
      AnchoredCloning.OrderedClique (fun x y => h x y = true) f) → (check g ↔ check h)

/-- Existence for the free-core problem, for any constraint on the vertex
clique-count profile (or other invariant of all labeled r-cliques). -/
theorem unanchored {n : Nat} (U : Fin n → Bool) (r m : Nat) (hr : 2 ≤ r)
    (check : (Fin n → Fin n → Bool) → Prop) (invariant : Invariant r check) :
    (∃ g : Fin n → Fin n → Bool,
      (∀ x, g x x = false) ∧ (∀ x y, g x y = g y x) ∧
      AnchoredNormalize.Free g U r ∧ AnchoredCount.edgeCount g (List.finRange n) = m ∧ check g) ↔
    (∃ h : Fin n → Fin n → Bool,
      AnchoredCount.edgeCount (AnchoredDelete.coreOnly h U) (List.finRange n) ≤ m ∧
      Certificate h U r m ∧ check (AnchoredDelete.coreOnly h U)) := by
  have hp : 0 < r := by omega
  constructor
  · intro he
    obtain ⟨g,gi,gs,gf,ge,gc⟩ := he
    have f : Feasible g U r m := ⟨g,gi,gs,fun _ _ _ _ => rfl,gf,ge⟩
    obtain ⟨hl,cert⟩ := (iff_certificate g U r m hp).mp f
    exact ⟨g,hl,cert,(invariant _ _ (core_cliques (fun _ _ _ _ => rfl) gf)).mp gc⟩
  · intro he
    obtain ⟨h,hl,cert,hc⟩ := he
    obtain ⟨g,gi,gs,gh,gf,ge⟩ := (iff_certificate h U r m hp).mpr ⟨hl,cert⟩
    refine ⟨g,gi,gs,gf,ge,?_⟩
    exact (invariant _ _ (core_cliques gh gf)).mpr hc

#print axioms unanchored


/-- Given a finite enumeration of ordered tuples, count the tuples that
form a clique and contain the vertex. With a complete enumeration
without repetition, each ordinary clique is counted r! times. -/
noncomputable def orderedCount {n r : Nat} (tuples : List (Fin r → Fin n))
    (g : Fin n → Fin n → Bool) (v : Fin n) : Nat := by
  classical
  exact tuples.countP (fun f => decide ((∃ i, f i = v) ∧
    AnchoredCloning.OrderedClique (fun x y => g x y = true) f))

theorem profileInvariant {n r : Nat} (tuples : List (Fin r → Fin n))
    (target : Fin n → Nat) :
    Invariant r (fun graph => ∀ v, orderedCount tuples graph v = target v) := by
  classical
  intro g h same
  have eq (v) : orderedCount tuples g v = orderedCount tuples h v := by
    unfold orderedCount
    apply List.countP_congr
    intro f _
    simp [same f]
  simp only [eq]

#print axioms profileInvariant


/-- Exact labeled clique-profile feasibility reduces to bounded templates.
The supplied list contains every ordered r-tuple; no restrictions are needed
on its order, and no repetitions are needed for the usual count convention. -/
theorem exact_profile {n r m : Nat} (hr : 2 ≤ r) (ts : List (Fin r → Fin n))
    (complete : ∀ f : Fin r → Fin n, f ∈ ts) (target : Fin n → Nat) :
    let U := fun v => decide (target v = 0)
    (∃ g : Fin n → Fin n → Bool,
      (∀ x, g x x = false) ∧ (∀ x y, g x y = g y x) ∧
      AnchoredCount.edgeCount g (List.finRange n) = m ∧
      (∀ v, orderedCount ts g v = target v)) ↔
    (∃ h : Fin n → Fin n → Bool,
      AnchoredCount.edgeCount (AnchoredDelete.coreOnly h U) (List.finRange n) ≤ m ∧
      Certificate h U r m ∧
      (∀ v, orderedCount ts (AnchoredDelete.coreOnly h U) v = target v)) := by
  classical
  dsimp only
  let U := fun v => decide (target v = 0)
  have valid (g : Fin n → Fin n → Bool) (h : ∀ v, orderedCount ts g v = target v) :
      AnchoredNormalize.Free g U r := by
    intro f hf i
    have pos : 0 < orderedCount ts g (f i) := by
      unfold orderedCount
      apply List.countP_pos_iff.mpr
      exact ⟨f,complete f,by simpa using And.intro (Exists.intro i rfl) hf⟩
    have nz : target (f i) ≠ 0 := by rw [h] at pos; omega
    simp [U,nz]
  constructor
  · rintro ⟨g,gi,gs,ge,gc⟩
    exact (unanchored U r m hr _ (profileInvariant ts target)).mp ⟨g,gi,gs,valid g gc,ge,gc⟩
  · intro hx
    obtain ⟨g,gi,gs,_,ge,gc⟩ := (unanchored U r m hr _ (profileInvariant ts target)).mpr hx
    exact ⟨g,gi,gs,ge,gc⟩

#print axioms exact_profile

end FeasibleTemplate
