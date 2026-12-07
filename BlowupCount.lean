import AnchoredTemplate

namespace BlowupCount

def expand {T : Type} : List (T × Nat) → List T
  | [] => []
  | (x,s) :: rest => List.replicate s x ++ expand rest

def cross {T : Type} (adj : T → T → Bool) (x : T) : List (T × Nat) → Nat
  | [] => 0
  | (y,s) :: rest => (if adj x y then s else 0) + cross adj x rest

def weight {T : Type} (adj : T → T → Bool) : List (T × Nat) → Nat
  | [] => 0
  | (x,s) :: rest => s * cross adj x rest + weight adj rest

theorem cross_eq {T : Type} (adj : T → T → Bool) (x : T) (l : List (T × Nat)) :
    (expand l).countP (adj x) = cross adj x l := by
  induction l with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨y,s⟩ := row
    simp [expand,cross,List.countP_replicate,ih]

theorem expansion_eq {T : Type} (adj : T → T → Bool) (h : ∀ t, adj t t = false)
    (l : List (T × Nat)) : AnchoredCount.edgeCount adj (expand l) = weight adj l := by
  induction l with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨x,s⟩ := row
    rw [expand,weight,AnchoredCount.edgeCount_append,ih]
    have exactCross := AnchoredCount.incident_exact adj (adj x) (List.replicate s x) (expand rest)
      (by intro a ha b hb; simp at ha hb; rw [ha.2,hb.2]; exact h x)
      (by intro a ha b _; simp at ha; rw [ha.2])
    rw [exactCross,List.length_replicate,cross_eq]

theorem pullback {V T : Type} (adj : T → T → Bool) (p : V → T) (l : List V) :
    AnchoredCount.edgeCount (fun v w => adj (p v) (p w)) l =
    AnchoredCount.edgeCount adj (l.map p) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [AnchoredCount.edgeCount,List.countP_map,Function.comp_def,ih]

def grouped {T : Type} [DecidableEq T] (l ks : List T) : List (T × Nat) :=
  ks.map (fun x => (x,l.countP (fun y => decide (y = x))))

theorem singleton_filter {T : Type} [DecidableEq T] (t : T) (l : List T) :
    l.filter (fun x => decide (x=t)) = List.replicate (l.countP (fun x => decide (x=t))) t := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=t
    · subst x
      simp [ih,List.replicate_succ]
    · simp [h,ih]

theorem group_perm {T : Type} [DecidableEq T] (l ks : List T) (hnd : ks.Nodup)
    (cover : ∀ x ∈ l, x ∈ ks) : List.Perm (expand (grouped l ks)) l := by
  induction ks generalizing l with
  | nil =>
    cases l with
    | nil => exact .nil
    | cons x xs =>
      have h := cover x (by simp)
      simp at h
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hnd
    let rest := l.filter (fun x => !(decide (x=t)))
    have rest_cover (x) (hx : x ∈ rest) : x ∈ ts := by
      have h := List.mem_filter.mp hx
      have hn : x ≠ t := by simpa using h.2
      exact (List.mem_cons.mp (cover x h.1)).resolve_left hn
    have count_eq (x) (hx : x ∈ ts) : rest.countP (fun y => decide (y=x)) =
        l.countP (fun y => decide (y=x)) := by
      have hxt : x ≠ t := fun e => ht (e ▸ hx)
      unfold rest
      rw [List.countP_filter]
      apply AnchoredCount.count_same
      intro y _
      by_cases hy : y=x
      · subst y
        simp [hxt]
      · simp [hy]
    have group_eq : grouped rest ts = grouped l ts := by
      apply List.map_congr_left
      intro x hx
      rw [count_eq x hx]
    have gp := ih rest hts rest_cover
    rw [group_eq] at gp
    have perm := List.filter_append_perm (fun x => decide (x=t)) l
    rw [singleton_filter] at perm
    exact (List.Perm.append_left _ gp).trans perm

/-- The exact number of edges of a labeled blowup can be computed on its
small template, by multiplying all cross-edge contributions by the class sizes. -/
theorem weighted_pullback {V T : Type} [DecidableEq T] (adj : T → T → Bool)
    (p : V → T) (l : List V) (ks : List T)
    (hnd : ks.Nodup) (cover : ∀ x ∈ l.map p, x ∈ ks)
    (hdiag : ∀ t, adj t t = false) (hs : ∀ x y, adj x y = adj y x) :
    AnchoredCount.edgeCount (fun v w => adj (p v) (p w)) l =
      weight adj (grouped (l.map p) ks) := by
  rw [pullback, ← AnchoredCount.edgeCount_perm adj hs (group_perm _ _ hnd cover), expansion_eq adj hdiag]

#print axioms weighted_pullback
end BlowupCount
