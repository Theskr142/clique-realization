import AnchoredStep

namespace AnchoredParts

theorem argmax {V : Type} (weight : V → Nat) (xs : List V) (h : xs ≠ []) :
    ∃ v ∈ xs, ∀ x ∈ xs, weight x ≤ weight v := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons a tail ih =>
    by_cases he : tail = []
    · subst tail
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨v, hv, hmax⟩ := ih he
      by_cases hle : weight a ≤ weight v
      · refine ⟨v, by simp [hv], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact hle
        · exact hmax _ ht
      · refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax _ ht) (Nat.le_of_lt (Nat.lt_of_not_ge hle))

theorem remainderShrinks {V : Type} (all : List V) (R : V → Bool)
    (adj : V → V → Bool) (v : V) (hm : v ∈ all)
    (hv : R v = true) (hi : adj v v = false) :
    (all.filter (fun x => R x && adj v x)).length < (all.filter R).length := by
  let inside := all.filter R
  have he : all.filter (fun x => R x && adj v x) = inside.filter (adj v) := by
    simp [inside, List.filter_filter, Bool.and_comm]
  rw [he]
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro same
  have vInside : v ∈ inside := List.mem_filter.mpr ⟨hm, hv⟩
  have yes := (List.length_filter_eq_length_iff.mp same) v vInside
  simp [hi] at yes

theorem priorCompletePreserved {V : Type} (adj : V → V → Bool) (R : V → Bool)
    (v p : V) (hv : R v = true) (hp : R p = false)
    (hold : ∀ x, R x = true → adj p x = true) :
    ∀ x, R x = true →
      AnchoredCount.clone adj (fun y => R y && !adj v y) v p x = true := by
  intro x hx
  unfold AnchoredCount.clone
  simp only [hp, Bool.false_and, Bool.false_eq_true, if_false]
  split
  · exact hold _ hv
  · exact hold _ hx

/-- Extract one clique vertex per class. A clique-free outside part cannot
have r nonempty complete multipartite classes, for any positive r. -/
theorem numberOfParts_lt {V : Type} (adj : V → V → Bool)
    (U : V → Bool) (color : V → Nat) (r q : Nat) (positive : 0 < r)
    (nonempty : ∀ j < q, ∃ v, U v = true ∧ color v = j)
    (complete : ∀ u v, U u = true → U v = true → color u ≠ color v → adj u v = true)
    (free : ∀ f : Fin r → V, AnchoredCloning.OrderedClique (fun u v => adj u v = true) f →
      ∀ i, U (f i) = false) :
    q < r := by
  classical
  by_cases done : q < r
  · exact done
  have h : r ≤ q := Nat.le_of_not_gt done
  exfalso
  have witness (i : Fin r) : ∃ v, U v = true ∧ color v = i.val :=
    nonempty i.val (Nat.lt_of_lt_of_le i.isLt h)
  let f : Fin r → V := fun i => Classical.choose (witness i)
  have wf (i : Fin r) : U (f i) = true ∧ color (f i) = i.val :=
    Classical.choose_spec (witness i)
  have fc : AnchoredCloning.OrderedClique (fun u v => adj u v = true) f := by
    intro i j hij
    apply complete _ _ (wf i).1 (wf j).1
    rw [(wf i).2, (wf j).2]
    exact fun eq => hij (Fin.ext eq)
  let i : Fin r := ⟨0, positive⟩
  have contra := free f fc i
  rw [(wf i).1] at contra
  contradiction

#print axioms argmax
#print axioms remainderShrinks
#print axioms numberOfParts_lt
end AnchoredParts
