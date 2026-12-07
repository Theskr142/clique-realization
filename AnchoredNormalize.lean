import AnchoredParts

namespace AnchoredNormalize

def Free {V : Type} (adj : V → V → Bool) (U : V → Bool) (r : Nat) : Prop :=
  ∀ f : Fin r → V, AnchoredCloning.OrderedClique (fun x y => adj x y = true) f →
    ∀ i, U (f i) = false

structure Outcome {V : Type} (adj : V → V → Bool) (all : List V)
    (R U : V → Bool) (r : Nat) where
  graph : V → V → Bool
  q : Nat
  color : V → Nat
  irr : ∀ x, graph x x = false
  symm : ∀ x y, graph x y = graph y x
  free : Free graph U r
  edge : AnchoredCount.edgeCount adj all ≤ AnchoredCount.edgeCount graph all
  unchanged : ∀ x y, R x = false → R y = false → graph x y = adj x y
  keepComplete : ∀ p, R p = false → (∀ x, R x = true → adj p x = true) →
    ∀ x, R x = true → graph p x = true
  bound : ∀ x, R x = true → color x < q
  surj : ∀ j < q, ∃ x, R x = true ∧ color x = j
  within : ∀ x y, R x = true → R y = true → graph x y = decide (color x ≠ color y)
  uniform : ∀ x y p, R x = true → R y = true → R p = false →
    color x = color y → graph x p = graph y p

theorem normalize {V : Type} (all : List V) (hall : ∀ x : V, x ∈ all)
    (U : V → Bool) (r : Nat) (n : Nat) :
    ∀ (adj : V → V → Bool) (R : V → Bool), (all.filter R).length = n →
      (∀ x, R x = true → U x = true) →
      (∀ x, adj x x = false) → (∀ x y, adj x y = adj y x) → Free adj U r →
      Nonempty (Outcome adj all R U r) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro adj R hn hRU hirr hsym hfree
    by_cases he : all.filter R = []
    · have hR (x) (hx : R x = true) : False := by
        have hm : x ∈ all.filter R := List.mem_filter.mpr ⟨hall x, hx⟩
        simp [he] at hm
      refine ⟨⟨adj, 0, fun _ => 0, hirr, hsym, hfree, Nat.le_refl _,
        fun _ _ _ _ => rfl, fun _ _ h => h, ?_, ?_, ?_, ?_⟩⟩
      · exact fun x hx => (hR x hx).elim
      · exact fun _ hj => (Nat.not_lt_zero _ hj).elim
      · exact fun x _ hx _ => (hR x hx).elim
      · exact fun x _ _ hx => (hR x hx).elim
    obtain ⟨v, hv, hvmax⟩ := AnchoredParts.argmax
      (fun x => all.countP (adj x)) (all.filter R) he
    have hvR := (List.mem_filter.mp hv).2
    let A := fun x => R x && !adj v x
    let B := fun x => R x && adj v x
    let g := AnchoredCount.clone adj A v
    have maxR (x) (hx : x ∈ all) (hRx : R x = true) :=
      hvmax x (List.mem_filter.mpr ⟨hx,hRx⟩)
    obtain ⟨hAv, hAind, hAB, hOff, hgFree, hedge⟩ :=
      AnchoredStep.carve adj all R U r v hRU hvR hirr hsym maxR hfree
    have hAir (x) (hx : A x = true) : R x = true := by
      have h : R x = true ∧ adj v x = false := by simpa [A] using hx
      exact h.1
    have hBir (x) (hx : B x = true) : R x = true := by
      have h : R x = true ∧ adj v x = true := by simpa [B] using hx
      exact h.1
    have hbnot (x) (hx : A x = true) : B x = false := by
      have h : adj v x = false := by simpa [A, hAir x hx] using hx
      simp [B,h]
    have hanot (x) (hx : B x = true) : A x = false := by
      have h : adj v x = true := by
        have h : R x = true ∧ adj v x = true := by simpa [B] using hx
        exact h.2
      simp [A,h]
    have bcase (x) (hx : R x = true) (ha : A x = false) : B x = true := by
      have h : adj v x = true := by simpa [A,hx] using ha
      simp [B,hx,h]
    have outsideA (x) (hx : R x = false) : A x = false := by simp [A,hx]
    have outsideB (x) (hx : R x = false) : B x = false := by simp [B,hx]
    have shr := AnchoredParts.remainderShrinks all R adj v (hall v) hvR (hirr v)
    have shr' : (all.filter B).length < n := hn ▸ shr
    have gi (x) : g x x = false := by unfold g AnchoredCount.clone; apply hirr
    have gs (x y) : g x y = g y x := hsym _ _
    obtain ⟨out⟩ := ih _ shr' g B rfl (fun x hx => hRU _ (hBir x hx)) gi gs hgFree
    have hAv' : A v = true := hAv
    let color := fun x => if A x then 0 else out.color x + 1
    refine ⟨⟨out.graph, out.q+1, color, out.irr, out.symm, out.free,
      Nat.le_trans hedge out.edge, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x y hx hy
      exact (out.unchanged _ _ (outsideB x hx) (outsideB y hy)).trans
        (hOff _ _ (outsideA x hx) (outsideA y hy))
    · intro p hp hold x hx
      have old := AnchoredParts.priorCompletePreserved adj R v p hvR hp hold
      cases hAx : A x
      · exact out.keepComplete _ (outsideB p hp) (fun y hy => old y (hBir y hy))
          x (bcase x hx hAx)
      · exact (out.unchanged _ _ (outsideB p hp) (hbnot x hAx)).trans (old x hx)
    · intro x hx
      cases h : A x
      · simpa [color,h] using Nat.succ_lt_succ (out.bound x (bcase x hx h))
      · simp [color,h]
    · intro j hj
      cases j with
      | zero => exact ⟨v,hvR,by simp [color,hAv']⟩
      | succ j =>
        have hj' : j < out.q := by omega
        obtain ⟨x,hx,hc⟩ := out.surj j hj'
        exact ⟨x,hBir x hx,by simp [color,hanot x hx,hc]⟩
    · intro x y hx hy
      cases ha : A x <;> cases hb : A y
      · have hw := out.within x y (bcase x hx ha) (bcase y hy hb)
        simpa [color,ha,hb] using hw
      · rw [out.symm]
        have hh := out.keepComplete y (hbnot y hb)
          (fun z hz => hAB y z hb (hBir z hz) (hanot z hz)) x (bcase x hx ha)
        simpa [color,ha,hb] using hh
      · have hh := out.keepComplete x (hbnot x ha)
          (fun z hz => hAB x z ha (hBir z hz) (hanot z hz)) y (bcase y hy hb)
        simpa [color,ha,hb] using hh
      · have hh := (out.unchanged x y (hbnot x ha) (hbnot y hb)).trans
          (hAind x y ha hb)
        simpa [color,ha,hb] using hh
    · intro x y p hx hy hp hc
      cases ha : A x <;> cases hb : A y
      · exact out.uniform x y p (bcase x hx ha) (bcase y hy hb) (outsideB p hp)
          (by simpa [color,ha,hb] using hc)
      · simp [color,ha,hb] at hc
      · simp [color,ha,hb] at hc
      · rw [out.unchanged _ _ (hbnot _ ha) (outsideB _ hp),
            out.unchanged _ _ (hbnot _ hb) (outsideB _ hp)]
        simp [g,AnchoredCount.clone,ha,hb]

theorem structural {V : Type} (all : List V) (hall : ∀ x : V, x ∈ all)
    (adj : V → V → Bool) (U : V → Bool) (r : Nat)
    (positive : 0 < r) (hirr : ∀ x, adj x x = false)
    (hsym : ∀ x y, adj x y = adj y x) (hf : Free adj U r) :
    ∃ out : Outcome adj all U U r, out.q < r := by
  obtain ⟨out⟩ := normalize all hall U r (all.filter U).length adj U rfl
    (fun _ hx => hx) hirr hsym hf
  refine ⟨out, AnchoredParts.numberOfParts_lt out.graph U out.color r out.q positive out.surj ?_ out.free⟩
  intro x y hx hy hneq
  simpa [hneq] using out.within x y hx hy

/-- Finite labeled version: if no r-clique meets U, then there is an
edge-count-dominating extension with the same graph outside U and
fewer than r homogeneous independent classes covering U. -/
theorem labeled {n r : Nat} (adj : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (positive : 0 < r) (hirr : ∀ x, adj x x = false)
    (hsym : ∀ x y, adj x y = adj y x) (hf : Free adj U r) :
    ∃ out : Outcome adj (List.finRange n) U U r, out.q < r ∧
      (∀ f : Fin r → Fin n,
        AnchoredCloning.OrderedClique (fun x y => out.graph x y = true) f ↔
        AnchoredCloning.OrderedClique (fun x y => adj x y = true) f) := by
  obtain ⟨out,hq⟩ := structural (List.finRange n) List.mem_finRange adj U r positive hirr hsym hf
  refine ⟨out,hq,fun f => ⟨?_,?_⟩⟩
  · intro hc i j hij
    have he := hc i j hij
    change out.graph (f i) (f j) = true at he
    rw [out.unchanged _ _ (out.free f hc i) (out.free f hc j)] at he
    exact he
  · intro hc i j hij
    rw [out.unchanged _ _ (hf f hc i) (hf f hc j)]
    exact hc i j hij

#print axioms labeled
#print axioms normalize
#print axioms structural
end AnchoredNormalize
