import Std

namespace SizeCertificate

structure Row where
  a : Int
  b : Int
  w : Int

def delta (r : Row) : Int := r.b-r.a
def costDiff (r : Row) : Int :=
  (r.b-r.w)*(r.b-r.w) - (r.a-r.w)*(r.a-r.w)

/-- The next unselected marginal cost is at least 2t+1 and
the last selected cost (if any) is at most 2t+1. -/
def Level (r : Row) (t : Int) : Prop :=
  1 ≤ r.a ∧ 1 ≤ r.b ∧ t ≤ r.a-r.w ∧ (1 < r.a → r.a-r.w ≤ t+1)

theorem oneCoordinate (r : Row) (t : Int) (h : Level r t) :
    (2*t+1)*delta r ≤ costDiff r := by
  rcases h with ⟨ha, hb, hlo, hhi⟩
  let d := delta r
  let x := r.a-r.w
  have hd : d = r.b-r.a := rfl
  have hx : x = r.a-r.w := rfl
  have hx' : r.b-r.w = x + d := by omega
  have hp : 0 ≤ d*(d+2*x-(2*t+1)) := by
    by_cases h : d = 0
    · simp [h]
    by_cases hpos : 0 < d
    · exact Int.mul_nonneg (by omega) (by omega)
    · have hupper : x ≤ t+1 := hhi (by omega)
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have algebra : d*(d+2*x-(2*t+1)) = costDiff r - (2*t+1)*d := by
    unfold costDiff
    rw [hx', ← hx]
    simp only [show (2:Int) = 1+1 from rfl, Int.add_mul, Int.one_mul,
      Int.mul_add, Int.mul_sub]
    simp only [Int.mul_comm x d, Int.mul_comm t d, Int.mul_one]
    omega
  rw [algebra] at hp
  exact Int.sub_nonneg.mp hp

def deltaSum (l : List Row) : Int := (l.map delta).sum
def totalDiff (l : List Row) : Int := (l.map costDiff).sum

theorem sumCertificate (l : List Row) (t : Int) (h : ∀ r ∈ l, Level r t) :
    (2*t+1)*deltaSum l ≤ totalDiff l := by
  induction l with
  | nil => simp [deltaSum,totalDiff]
  | cons r rest ih =>
    have head := oneCoordinate r t (h r (by simp))
    have tail := ih (fun x hx => h x (by simp [hx]))
    have hh := Int.add_le_add head tail
    simpa [deltaSum,totalDiff,Int.mul_add] using hh

/-- Equal total sizes and the level inequalities certify a global optimum. -/
theorem exact (l : List Row) (t : Int) (h : ∀ r ∈ l, Level r t)
    (hsize : deltaSum l = 0) : 0 ≤ totalDiff l := by
  simpa [hsize] using sumCertificate l t h

#print axioms exact

/-- One coordinate of the binary-searched level allocation is either the
base size max(1,w+t) or one more, with an increment only at an active coordinate. -/
theorem levelAllocation (r : Row) (t : Int) (hb : 1 ≤ r.b)
    (h : r.a = max 1 (r.w+t) ∨ (1 ≤ r.w+t ∧ r.a = r.w+t+1)) :
    Level r t := by
  rcases h with h | ⟨ht,h⟩
  · by_cases hand : 1 ≤ r.w+t
    · rw [Int.max_eq_right hand] at h
      exact ⟨by omega,hb,by omega,fun _ => by omega⟩
    · rw [Int.max_eq_left (by omega)] at h
      exact ⟨by omega,hb,by omega,fun hgt => by omega⟩
  · exact ⟨by omega,hb,by omega,fun _ => by omega⟩

theorem exactAllocation (l : List Row) (t : Int)
    (h : ∀ r ∈ l, 1 ≤ r.b ∧
      (r.a = max 1 (r.w+t) ∨ (1 ≤ r.w+t ∧ r.a = r.w+t+1)))
    (hsize : deltaSum l = 0) : 0 ≤ totalDiff l := by
  exact exact l t (fun r hr => levelAllocation r t (h r hr).1 (h r hr).2) hsize

#print axioms exactAllocation


def base (w t : Int) : Int := max 1 (w+t)

theorem base_next (w t : Int) :
    base w (t+1) = base w t + if 1 ≤ w+t then 1 else 0 := by
  unfold base
  by_cases h : 1 ≤ w+t
  · simp [h, Int.max_eq_right h, Int.max_eq_right (show 1 ≤ w+(t+1) from by omega)]
    omega
  · simp [h, Int.max_eq_left (show w+t ≤ 1 from by omega),
      Int.max_eq_left (show w+(t+1) ≤ 1 from by omega)]

#print axioms base_next

end SizeCertificate
