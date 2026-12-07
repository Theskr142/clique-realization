import Std

namespace AnchoredCount
def incident {V : Type} (adj : V → V → Bool) : List V → List V → Nat
  | [], _ => 0
  | x :: xs, rest => (xs ++ rest).countP (adj x) + incident adj xs rest

def edgeCount {V : Type} (adj : V → V → Bool) : List V → Nat
  | [] => 0
  | x :: xs => xs.countP (adj x) + edgeCount adj xs

theorem edgeCount_append {V : Type} (adj : V → V → Bool) (cut rest : List V) :
    edgeCount adj (cut ++ rest) = incident adj cut rest + edgeCount adj rest := by
  induction cut with
  | nil => simp [incident]
  | cons x xs ih =>
    simp [edgeCount, incident, ih, Nat.add_assoc]

theorem countP_cons_ge {V : Type} (p : V → Bool) (x : V) (l : List V) :
    l.countP p ≤ (x :: l).countP p := by
  cases hx : p x <;> simp [hx]

theorem incident_bound {V : Type} (adj : V → V → Bool) (cut rest : List V) (d : Nat)
    (h : ∀ x ∈ cut, (cut ++ rest).countP (adj x) ≤ d) :
    incident adj cut rest ≤ cut.length * d := by
  induction cut with
  | nil => simp [incident]
  | cons a tail ih =>
    have headD : (tail ++ rest).countP (adj a) ≤ d :=
      Nat.le_trans (countP_cons_ge (adj a) a (tail ++ rest)) (h a (by simp))
    have tailD : ∀ x ∈ tail, (tail ++ rest).countP (adj x) ≤ d :=
      fun x hx => Nat.le_trans (countP_cons_ge (adj x) a (tail ++ rest)) (h x (by simp [hx]))
    have := Nat.add_le_add headD (ih tailD)
    simpa [incident, Nat.add_mul, Nat.add_comm] using this

theorem count_same {V : Type} (p q : V → Bool) (l : List V)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  apply List.countP_congr
  intro x hx
  rw [h x hx]

theorem count_none {V : Type} (p : V → Bool) (l : List V)
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  calc
    l.countP p = l.countP (fun _ => false) := count_same _ _ _ h
    _ = 0 := by simp

theorem incident_exact {V : Type} (adj : V → V → Bool) (p : V → Bool)
    (cut rest : List V) (hin : ∀ x ∈ cut, ∀ y ∈ cut, adj x y = false)
    (hout : ∀ x ∈ cut, ∀ y ∈ rest, adj x y = p y) :
    incident adj cut rest = cut.length * rest.countP p := by
  induction cut with
  | nil => simp [incident]
  | cons a tail ih =>
    have hf : tail.countP (adj a) = 0 :=
      count_none _ _ (fun y hy => hin a (by simp) y (by simp [hy]))
    have hs : rest.countP (adj a) = rest.countP p :=
      count_same _ _ _ (hout a (by simp))
    have stepTail := ih
      (fun x hx y hy => hin x (by simp [hx]) y (by simp [hy]))
      (fun x hx y hy => hout x (by simp [hx]) y hy)
    simp [incident, List.countP_append, hf, hs, stepTail, Nat.add_mul, Nat.add_comm]

def clone {V : Type} (adj : V → V → Bool) (inCut : V → Bool) (v x y : V) : Bool :=
  adj (if inCut x then v else x) (if inCut y then v else y)

theorem outside_same {V : Type} (adj : V → V → Bool) (inCut : V → Bool)
    (v : V) (rest : List V) (hrest : ∀ x ∈ rest, inCut x = false) :
    edgeCount (clone adj inCut v) rest = edgeCount adj rest := by
  induction rest with
  | nil => rfl
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, inCut y = false := fun y hy => hrest y (by simp [hy])
    have hx := hrest x (by simp)
    have hc : xs.countP (clone adj inCut v x) = xs.countP (adj x) :=
      count_same _ _ _ (fun y hy => by simp [clone, hx, hxs y hy])
    simp [edgeCount, hc, ih hxs]

/-- For the ordered enumeration cut ++ rest of a simple graph's vertices,
the representative has maximum degree on the cut and no cut neighbors.
Replacing the cut by independent copies cannot decrease the number of edges. -/
theorem clone_edgeCount_nondecreasing {V : Type} (adj : V → V → Bool) (inCut : V → Bool)
    (v : V) (cut rest : List V)
    (hcut : ∀ x ∈ cut, inCut x = true)
    (hrest : ∀ x ∈ rest, inCut x = false)
    (hgap : ∀ x ∈ cut, adj v x = false)
    (hirr : adj v v = false)
    (hmax : ∀ x ∈ cut, (cut ++ rest).countP (adj x) ≤ (cut ++ rest).countP (adj v)) :
    edgeCount adj (cut ++ rest) ≤ edgeCount (clone adj inCut v) (cut ++ rest) := by
  have hdeg : (cut ++ rest).countP (adj v) = rest.countP (adj v) := by
    simp [List.countP_append, count_none _ _ hgap]
  have h1 := incident_bound adj cut rest (rest.countP (adj v))
    (fun x hx => hdeg ▸ hmax x hx)
  have h2 := incident_exact (clone adj inCut v) (adj v) cut rest
    (fun x hx y hy => by simp [clone, hcut x hx, hcut y hy, hirr])
    (fun x hx y hy => by simp [clone, hcut x hx, hrest y hy])
  have h3 := outside_same adj inCut v rest hrest
  rw [edgeCount_append, edgeCount_append, h2, h3]
  exact Nat.add_le_add_right h1 _

theorem edgeCount_perm {V : Type} (adj : V → V → Bool)
    (hsymm : ∀ x y, adj x y = adj y x)
    {xs ys : List V} (h : List.Perm xs ys) :
    edgeCount adj xs = edgeCount adj ys := by
  induction h with
  | nil => rfl
  | cons x hp ih =>
    simp [edgeCount, hp.countP_eq (adj x), ih]
  | swap x y tail =>
    simp only [edgeCount, List.countP_cons, hsymm x y]
    split <;> omega
  | trans _ _ h1 h2 => exact h1.trans h2

#print axioms edgeCount_perm
#print axioms clone_edgeCount_nondecreasing
end AnchoredCount
