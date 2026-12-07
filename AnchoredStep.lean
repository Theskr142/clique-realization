import AnchoredCloning
import AnchoredCount

namespace AnchoredStep

/-- One legal step of anchored symmetrization. The list 'all' is an
enumeration of the graph's universe for the edge-count comparison.
The remainder is outside the core. -/
theorem carve {V : Type} (adj : V → V → Bool) (all : List V)
    (R U : V → Bool) (r : Nat) (v : V)
    (hRU : ∀ x, R x = true → U x = true)
    (hv : R v = true)
    (hirr : ∀ x, adj x x = false)
    (hsymm : ∀ x y, adj x y = adj y x)
    (hmax : ∀ x ∈ all, R x = true →
      all.countP (adj x) ≤ all.countP (adj v))
    (hfree : ∀ f : Fin r → V, AnchoredCloning.OrderedClique (fun x y => adj x y = true) f →
      ∀ i, U (f i) = false) :
    let A := fun x => R x && !adj v x
    let newAdj := AnchoredCount.clone adj A v
    A v = true ∧
    (∀ x y, A x = true → A y = true → newAdj x y = false) ∧
    (∀ x y, A x = true → R y = true → A y = false → newAdj x y = true) ∧
    (∀ x y, A x = false → A y = false → newAdj x y = adj x y) ∧
    (∀ f : Fin r → V, AnchoredCloning.OrderedClique (fun x y => newAdj x y = true) f →
      ∀ i, U (f i) = false) ∧
    AnchoredCount.edgeCount adj all ≤ AnchoredCount.edgeCount newAdj all := by
  dsimp only
  let A := fun x => R x && !adj v x
  let cut := all.filter A
  let rest := all.filter (fun x => !A x)
  have perm : List.Perm (cut ++ rest) all := List.filter_append_perm A all
  have ha {x} : A x = true → R x = true ∧ adj v x = false := by
    simp [A]
  have hr {x} (hy : R x = true) (hn : A x = false) : adj v x = true := by
    simpa [A, hy] using hn
  have hcut (x) (hx : x ∈ cut) : A x = true := (List.mem_filter.mp hx).2
  have hrest (x) (hx : x ∈ rest) : A x = false := by
    simpa using (List.mem_filter.mp hx).2
  refine ⟨by simp [hv, hirr], ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    simp [AnchoredCount.clone, hx, hy, hirr]
  · intro x y hx hy hh
    simp [AnchoredCount.clone, hx, hr hy hh]
  · intro x y hx hy
    simp [AnchoredCount.clone, hx, hy]
  · intro f hf i
    cases hu : U (f i)
    · rfl
    · have oldFree : ∀ g : Fin r → V, AnchoredCloning.OrderedClique (fun x y => adj x y = true) g →
          ∀ j, ¬ U (g j) = true := by
        intro g hg j
        rw [hfree g hg j]
        decide
      have hadj (x y) :
          AnchoredCount.clone adj A v x y = true ↔
          AnchoredCloning.clone (fun x y => adj x y = true) (fun x => A x = true) v x y := by
        cases hx : A x <;> cases hy : A y <;>
          simp [AnchoredCount.clone, AnchoredCloning.clone, AnchoredCloning.rep, hx, hy]
      have hc : AnchoredCloning.OrderedClique
          (AnchoredCloning.clone (fun x y => adj x y = true) (fun x => A x = true) v) f :=
        fun x y hxy => (hadj _ _).mp (hf _ _ hxy)
      exact (AnchoredCloning.clone_preserves_no_outside_clique
        (U := fun x => U x = true) (A := fun x => A x = true) (v := v)
        (hRU _ hv) oldFree f hc i hu).elim
  · have hm (x) (hx : x ∈ cut) :
        (cut ++ rest).countP (adj x) ≤ (cut ++ rest).countP (adj v) := by
      rw [perm.countP_eq (adj x), perm.countP_eq (adj v)]
      exact hmax x (List.mem_filter.mp hx).1 (ha (hcut x hx)).1
    have newSymm (x y) : AnchoredCount.clone adj A v x y = AnchoredCount.clone adj A v y x :=
      hsymm _ _
    rw [← AnchoredCount.edgeCount_perm adj hsymm perm,
        ← AnchoredCount.edgeCount_perm (AnchoredCount.clone adj A v) newSymm perm]
    exact AnchoredCount.clone_edgeCount_nondecreasing adj A v cut rest
      hcut hrest (fun x hx => (ha (hcut x hx)).2) (hirr v) hm

#print axioms carve
end AnchoredStep
