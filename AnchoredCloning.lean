import Std

/-! Checked local lemma for anchored Zykov cloning.
The edge-count calculation, recursive algorithm, and runtime bound are not
formalized here. An ordered clique is an enumeration of its vertices. -/

namespace AnchoredCloning

def OrderedClique {V : Type} (adj : V → V → Prop) {r : Nat}
    (vertices : Fin r → V) : Prop :=
  ∀ i j, i ≠ j → adj (vertices i) (vertices j)

def rep {V : Type} (A : V → Prop) [DecidablePred A] (v x : V) : V :=
  if A x then v else x

def clone {V : Type} (adj : V → V → Prop)
    (A : V → Prop) [DecidablePred A] (v : V) (x y : V) : Prop :=
  adj (rep A v x) (rep A v y)

theorem clone_irrefl {V : Type} {adj : V → V → Prop}
    (h : ∀ x, ¬ adj x x) (A : V → Prop) [DecidablePred A] (v : V) :
    ∀ x, ¬ clone adj A v x x := by
  intro x
  exact h (rep A v x)

theorem clone_symm {V : Type} {adj : V → V → Prop}
    (h : ∀ x y, adj x y → adj y x) (A : V → Prop) [DecidablePred A] (v : V) :
    ∀ x y, clone adj A v x y → clone adj A v y x := by
  intro x y edges
  exact h _ _ edges

theorem unchanged_off_cut {V : Type} {adj : V → V → Prop}
    (A : V → Prop) [DecidablePred A] (v x y : V)
    (hx : ¬ A x) (hy : ¬ A y) :
    clone adj A v x y ↔ adj x y := by
  simp [clone, rep, hx, hy]

theorem cut_independent {V : Type} {adj : V → V → Prop}
    (h : ∀ x, ¬ adj x x) (A : V → Prop) [DecidablePred A]
    (v x y : V) (hx : A x) (hy : A y) :
    ¬ clone adj A v x y := by
  simpa [clone, rep, hx, hy] using h v

theorem ordered_pullback {V : Type} {adj : V → V → Prop} {r : Nat}
    (A : V → Prop) [DecidablePred A] (v : V) (vertices : Fin r → V)
    (h : OrderedClique (clone adj A v) vertices) :
    OrderedClique adj (fun i => rep A v (vertices i)) := h

theorem ordered_vertices_distinct {V : Type}
    {adj : V → V → Prop} {r : Nat} {vertices : Fin r → V}
    (hirr : ∀ x, ¬ adj x x) (h : OrderedClique adj vertices) :
    ∀ i j, vertices i = vertices j → i = j := by
  intro i j equalVertices
  by_cases hij : i = j
  · exact hij
  · have edge := h i j hij
    rw [equalVertices] at edge
    exact (hirr _ edge).elim

/-- No clique touching the outside U can be introduced when all changes
clone some outside v to other outside vertices. -/
theorem clone_preserves_no_outside_clique {V : Type}
    {adj : V → V → Prop} {r : Nat} {U A : V → Prop}
    [DecidablePred A] {v : V}
    (hv : U v) (h : ∀ f : Fin r → V, OrderedClique adj f → ∀ i, ¬ U (f i)) :
    ∀ f : Fin r → V, OrderedClique (clone adj A v) f → ∀ i, ¬ U (f i) := by
  intro f hf i hui
  have old := h (fun j => rep A v (f j)) (ordered_pullback A v f hf) i
  by_cases hA : A (f i)
  · exact old (by simpa [rep, hA] using hv)
  · exact old (by simpa [rep, hA] using hui)

/-- Individual cliques in the untouched portion have exactly the old edge test. -/
theorem core_clique_iff {V : Type} {adj : V → V → Prop} {r : Nat}
    {U A : V → Prop} [DecidablePred A] {v : V}
    (hAU : ∀ x, A x → U x) (f : Fin r → V) (hcore : ∀ i, ¬ U (f i)) :
    OrderedClique (clone adj A v) f ↔ OrderedClique adj f := by
  have hcut (i : Fin r) : ¬ A (f i) := fun hi => hcore i (hAU _ hi)
  constructor
  · intro h i j hij
    exact (unchanged_off_cut A v (f i) (f j) (hcut i) (hcut j)).mp (h i j hij)
  · intro h i j hij
    exact (unchanged_off_cut A v (f i) (f j) (hcut i) (hcut j)).mpr (h i j hij)

#print axioms clone_preserves_no_outside_clique
#print axioms core_clique_iff
end AnchoredCloning
