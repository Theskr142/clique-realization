import AnchoredNormalize

namespace AnchoredDelete

private theorem count_mono {T : Type} (l : List T) (p q : T → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have htail := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- Keep all mandatory items and enough optional items to reach any
intermediate cardinality, without selecting a disallowed item. -/
theorem selectExact {T : Type} [DecidableEq T] (l : List T) (hn : l.Nodup)
    (lo hi : T → Bool) (m : Nat)
    (hsub : ∀ x ∈ l, lo x = true → hi x = true)
    (hlo : l.countP lo ≤ m) (hhi : m ≤ l.countP hi) :
    ∃ sel : T → Bool, l.countP sel = m ∧
      (∀ x ∈ l, lo x = true → sel x = true) ∧
      (∀ x ∈ l, sel x = true → hi x = true) := by
  induction l generalizing m with
  | nil =>
    exact ⟨fun _ => false, by simpa using (Nat.eq_zero_of_le_zero (by simpa using hhi)).symm,
      by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨hna, hnl⟩ := List.nodup_cons.mp hn
    have hs (x) (hx : x ∈ l) := hsub x (by simp [hx])
    have hm := count_mono l lo hi hs
    let keep := lo a || (hi a && decide (l.countP lo < m))
    have keepLo (h : lo a = true) : keep = true := by simp [keep,h]
    have keepHi (h : keep = true) : hi a = true := by
      cases ha : lo a
      · have hh : hi a = true ∧ l.countP lo < m := by simpa [keep,ha] using h
        exact hh.1
      · exact hsub a (by simp) ha
    let b := if keep then 1 else 0
    have bLo : l.countP lo ≤ m-b := by
      unfold b keep
      cases hp : lo a <;> cases hq : hi a <;>
        simp [hp] at hlo ⊢ <;>
        (try split) <;> omega
    have bHi : m-b ≤ l.countP hi := by
      unfold b keep
      cases hp : lo a <;> cases hq : hi a <;>
        simp [hq] at hhi ⊢ <;>
        (try split) <;> omega
    have bm : b ≤ m := by
      unfold b keep
      cases hp : lo a <;> cases hq : hi a <;>
        simp [hp] at hlo ⊢ <;>
        (try split) <;> omega
    obtain ⟨rest,hrest,hrestLo,hrestHi⟩ := ih hnl (m-b) hs bLo bHi
    let sel := fun x => if x = a then keep else rest x
    have sat : sel a = keep := by simp [sel]
    have satTail (x) (hx : x ∈ l) : sel x = rest x := by
      have hneq : x ≠ a := fun he => hna (he ▸ hx)
      simp [sel,hneq]
    refine ⟨sel, ?_, ?_, ?_⟩
    · have ht := AnchoredCount.count_same sel rest l satTail
      rw [List.countP_cons,sat,ht,hrest]
      cases hk : keep <;> simp [hk,b] at bm ⊢ <;> omega
    · intro x hx hxlo
      rcases List.mem_cons.mp hx with rfl | ht
      · exact sat.trans (keepLo hxlo)
      · exact (satTail _ ht).trans (hrestLo _ ht hxlo)
    · intro x hx hxsel
      rcases List.mem_cons.mp hx with rfl | ht
      · exact keepHi (sat.symm.trans hxsel)
      · exact hrestHi _ ht ((satTail _ ht).symm.trans hxsel)

#print axioms selectExact

def keys {V : Type} : List V → List (V × V)
  | [] => []
  | x :: xs => (xs.map (fun y => (x,y))) ++ keys xs

theorem mem_keys {V : Type} {l : List V} {x y : V} (h : (x,y) ∈ keys l) :
    x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [keys] at h
  | cons a l ih =>
    rw [keys, List.mem_append] at h
    rcases h with h|h
    · obtain ⟨z,hz,he⟩ := List.mem_map.mp h
      have ax : a = x := congrArg Prod.fst he
      have zy : z = y := congrArg Prod.snd he
      subst x; subst y
      simp [hz]
    · obtain ⟨hx,hy⟩ := ih h
      simp [hx,hy]

theorem keys_nodup {V : Type} (l : List V) (h : l.Nodup) : (keys l).Nodup := by
  induction l with
  | nil => simp [keys]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [keys,List.nodup_append]
    refine ⟨?_, ih hl, ?_⟩
    · rw [List.Nodup,List.pairwise_map]
      apply List.Pairwise.imp _ hl
      intro x y hne he
      exact hne (congrArg Prod.snd he)
    · intro x hx y hy he
      subst y
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      exact ha (mem_keys hy).1

theorem key_lt {n : Nat} {l : List (Fin n)} {x y : Fin n}
    (h : l.Pairwise (· < ·)) (xy : (x,y) ∈ keys l) : x < y := by
  induction l with
  | nil => simp [keys] at xy
  | cons a l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rw [keys,List.mem_append] at xy
    rcases xy with hm|hk
    · obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
      have ax : a = x := congrArg Prod.fst he
      have zy : z = y := congrArg Prod.snd he
      subst x; subst y
      exact head z hz
    · exact ih tail hk

theorem edgeCount_keys {V : Type} (adj : V → V → Bool) (l : List V) :
    AnchoredCount.edgeCount adj l = (keys l).countP (fun e => adj e.1 e.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [AnchoredCount.edgeCount, keys, ih, List.countP_map, Function.comp_def]

def coreOnly {V : Type} (adj : V → V → Bool) (U : V → Bool) (x y : V) : Bool :=
  adj x y && !U x && !U y

/-- Every intermediate total can be realized by deleting only edges that
touch U. In particular, if no clique of the desired size touches U, the
set of those cliques is unchanged. -/
theorem exactDeletion {n r : Nat} (adj : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (hirr : ∀ x, adj x x = false)
    (hsym : ∀ x y, adj x y = adj y x) (hf : AnchoredNormalize.Free adj U r) (m : Nat)
    (hmin : AnchoredCount.edgeCount (coreOnly adj U) (List.finRange n) ≤ m)
    (hmax : m ≤ AnchoredCount.edgeCount adj (List.finRange n)) :
    ∃ g : Fin n → Fin n → Bool,
      (∀ x, g x x = false) ∧ (∀ x y, g x y = g y x) ∧
      AnchoredCount.edgeCount g (List.finRange n) = m ∧
      (∀ x y, g x y = true → adj x y = true) ∧
      (∀ x y, U x = false → U y = false → x ≠ y → g x y = adj x y) ∧
      (∀ f : Fin r → Fin n,
        AnchoredCloning.OrderedClique (fun x y => g x y = true) f ↔
        AnchoredCloning.OrderedClique (fun x y => adj x y = true) f) := by
  let pairs := keys (List.finRange n)
  let lo := fun e : Fin n × Fin n => coreOnly adj U e.1 e.2
  let hi := fun e : Fin n × Fin n => adj e.1 e.2
  have sub (e) (_ : e ∈ pairs) (h : lo e = true) : hi e = true := by
    simp [lo, hi, coreOnly] at h ⊢
    exact h.1.1
  rw [edgeCount_keys] at hmin hmax
  obtain ⟨sel, hsel, selLo, selHi⟩ := selectExact pairs (keys_nodup _ (List.nodup_finRange n))
    lo hi m sub hmin hmax
  let value := fun e : Fin n × Fin n => if e ∈ pairs then sel e else hi e
  let g := fun x y : Fin n => if x < y then value (x,y) else if y < x then value (y,x) else false
  have below (e) (he : value e = true) : hi e = true := by
    by_cases h : e ∈ pairs
    · exact selHi e h (by simpa [value,h] using he)
    · simpa [value,h] using he
  have equalCore (x y) (hx : U x = false) (hy : U y = false) : value (x,y) = adj x y := by
    by_cases hm : (x,y) ∈ pairs
    · cases hh : adj x y
      · cases he : value (x,y)
        · rfl
        · have h := below (x,y) he
          simp [hi,hh] at h
      · have hlo : lo (x,y) = true := by simp [lo,coreOnly,hx,hy,hh]
        simp [value,hm,selLo _ hm hlo]
    · simp [value,hm,hi]
  have sameCore (x y) (hx : U x = false) (hy : U y = false) (hn : x ≠ y) :
      g x y = adj x y := by
    have hh : x < y ∨ y < x := by omega
    rcases hh with h|h
    · simp [g,h,equalCore x y hx hy]
    · simp [g,h,show ¬ x < y from by omega,equalCore y x hy hx,hsym y x]
  have graphSub (x y) (h : g x y = true) : adj x y = true := by
    unfold g at h
    split at h
    · exact below _ h
    · split at h
      · exact (hsym x y).trans (below _ h)
      · contradiction
  refine ⟨g, ?_, ?_, ?_, graphSub,sameCore, ?_⟩
  · intro x
    simp [g]
  · intro x y
    have hh : x < y ∨ x = y ∨ y < x := by omega
    rcases hh with h|h|h
    · simp [g,h,show ¬ y < x from by omega]
    · subst y; rfl
    · simp [g,h,show ¬ x < y from by omega]
  · rw [edgeCount_keys]
    have hEq : pairs.countP (fun e => g e.1 e.2) = pairs.countP sel := by
      apply AnchoredCount.count_same
      intro e he
      obtain ⟨x,y⟩ := e
      have hh := key_lt (List.pairwise_lt_finRange n) he
      simp [g,hh,value,he]
    exact hEq.trans hsel
  · intro f
    constructor
    · exact fun hc i j h => graphSub _ _ (hc i j h)
    · intro hc i j h
      have ii := hf f hc i
      have jj := hf f hc j
      have e := hc i j h
      change adj (f i) (f j) = true at e
      by_cases heq : f i = f j
      · rw [heq,hirr] at e
        contradiction
      · change g (f i) (f j) = true
        exact (sameCore _ _ ii jj heq).trans e

#print axioms exactDeletion


/-- The normalized graph supplies the upper endpoint. Every count from the
fixed core up to that endpoint realizes the original labeled cliques. -/
theorem normalizedInterval {n r : Nat} (adj : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (hr : 0 < r) (hi : ∀ x, adj x x = false)
    (hs : ∀ x y, adj x y = adj y x) (hf : AnchoredNormalize.Free adj U r) :
    ∃ out : AnchoredNormalize.Outcome adj (List.finRange n) U U r,
    out.q < r ∧ ∀ m,
      AnchoredCount.edgeCount (coreOnly adj U) (List.finRange n) ≤ m →
      m ≤ AnchoredCount.edgeCount out.graph (List.finRange n) →
      ∃ g : Fin n → Fin n → Bool,
        (∀ x, g x x = false) ∧ (∀ x y, g x y = g y x) ∧
        AnchoredCount.edgeCount g (List.finRange n) = m ∧
        (∀ x y, U x = false → U y = false → g x y = adj x y) ∧
        (∀ f : Fin r → Fin n,
          AnchoredCloning.OrderedClique (fun x y => g x y = true) f ↔
          AnchoredCloning.OrderedClique (fun x y => adj x y = true) f) := by
  obtain ⟨out,hq,origEq⟩ := AnchoredNormalize.labeled adj U hr hi hs hf
  refine ⟨out,hq,?_⟩
  intro m hmin hmax
  have same : coreOnly out.graph U = coreOnly adj U := by
    funext x y
    cases hx : U x <;> cases hy : U y <;>
      simp [coreOnly,hx,hy,out.unchanged x y]
  obtain ⟨g,gi,gs,ge,_,gc,gf⟩ := exactDeletion out.graph U out.irr out.symm out.free m
    (same.symm ▸ hmin) hmax
  refine ⟨g,gi,gs,ge,?_,fun f => (gf f).trans (origEq f)⟩
  intro x y hx hy
  by_cases h : x = y
  · subst y
    exact (gi x).trans (hi x).symm
  · exact (gc x y hx hy h).trans (out.unchanged x y hx hy)

#print axioms normalizedInterval

end AnchoredDelete
