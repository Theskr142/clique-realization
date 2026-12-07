import AnchoredDelete

namespace AnchoredTemplate

/-- Blowing up types to independent twins preserves the absence of cliques
that touch a marked type, provided every type is represented. -/
theorem free_iff {V T : Type} (graph : V → V → Bool) (template : T → T → Bool)
    (U : V → Bool) (marked : T → Bool) (p : V → T) (s : T → V) (r : Nat)
    (rightInv : ∀ x, p (s x) = x)
    (edges : ∀ v w, graph v w = template (p v) (p w))
    (marks : ∀ v, U v = marked (p v)) :
    AnchoredNormalize.Free graph U r ↔ AnchoredNormalize.Free template marked r := by
  constructor
  · intro hf f hc i
    have old : AnchoredCloning.OrderedClique (fun x y => graph x y = true) (fun j => s (f j)) := by
      intro a b h
      change graph (s (f a)) (s (f b)) = true
      rw [edges,rightInv,rightInv]
      exact hc a b h
    have h := hf (fun j => s (f j)) old i
    change U (s (f i)) = false at h
    rwa [marks,rightInv] at h
  · intro hf f hc i
    have old : AnchoredCloning.OrderedClique (fun x y => template x y = true) (fun j => p (f j)) := by
      intro a b h
      change template (p (f a)) (p (f b)) = true
      rw [← edges]
      exact hc a b h
    rw [marks]
    exact hf (fun j => p (f j)) old i

def Types {V : Type} (U : V → Bool) (q : Nat) :=
  Sum { x : V // U x = false } (Fin q)

def marked {V : Type} {U : V → Bool} {q : Nat} : Types U q → Bool
  | .inl _ => false
  | .inr _ => true

theorem compress {V : Type} {initial : V → V → Bool} {all : List V}
    {U : V → Bool} {r : Nat} (o : AnchoredNormalize.Outcome initial all U U r) :
    ∃ (p : V → Types U o.q) (s : Types U o.q → V), (∀ x, p (s x) = x) ∧
      (∀ v, U v = marked (p v)) ∧ (∀ v w, o.graph v w = o.graph (s (p v)) (s (p w))) := by
  classical
  let p := fun v : V =>
    if h : U v = true then Sum.inr (α := {x : V // U x = false}) (⟨o.color v, o.bound v h⟩ : Fin o.q)
    else Sum.inl (β := Fin o.q) (⟨v, by cases q : U v <;> simp_all⟩ : {x : V // U x = false})
  let choose (x : Fin o.q) := Classical.choose (o.surj x.val x.isLt)
  have ch (x : Fin o.q) : U (choose x) = true ∧ o.color (choose x) = x.val :=
    Classical.choose_spec (o.surj x.val x.isLt)
  let s : Types U o.q → V := fun t => match t with
    | .inl x => x.val
    | .inr x => choose x
  have properties (v : V) : U (s (p v)) = U v ∧
      (U v = false → s (p v) = v) ∧ (U v = true → o.color (s (p v)) = o.color v) := by
    cases hu : U v
    · simp [s,p,hu]
    · simp [s,p,hu,(ch _).1,(ch _).2]
  refine ⟨p,s,?_,?_,?_⟩
  · intro t
    cases t with
    | inl x =>
      have hx : ¬ U x.val = true := by simp [x.property]
      simp only [p,s,hx]
      exact congrArg Sum.inl (Subtype.ext rfl)
    | inr x =>
      simp only [p,s,(ch x).1,dif_pos]
      exact congrArg Sum.inr (Fin.ext (ch x).2)
  · intro v
    cases h : U v <;> simp [p,h,marked]
  · intro v w
    obtain ⟨pv,pv0,pv1⟩ := properties v
    obtain ⟨pw,pw0,pw1⟩ := properties w
    cases hv : U v <;> cases hw : U w
    · rw [pv0 hv,pw0 hw]
    · rw [pv0 hv,o.symm v w,o.symm v (s (p w))]
      exact o.uniform w (s (p w)) v hw (pw.trans hw) hv (pw1 hw).symm
    · rw [pw0 hw]
      exact o.uniform v (s (p v)) w hv (pv.trans hv) hw (pv1 hv).symm
    · rw [o.within _ _ hv hw,o.within _ _ (pv.trans hv) (pw.trans hw),pv1 hv,pw1 hw]

#print axioms free_iff
#print axioms compress
end AnchoredTemplate
