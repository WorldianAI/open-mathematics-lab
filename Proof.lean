import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

open PowerSeries
noncomputable section
namespace Barry
abbrev S := PowerSeries ℚ

def num (r : ℚ) : S := 1 - C r * X
def den (r : ℚ) : S := 1 - C (r+1)*X + C (r-2)*X^2 + C r*X^3
def printed (r : ℚ) : S := 1 + C (r+1)*X + C (r-2)*X^2 + C r*X^3

def cat (t : S) : S := subst t (PowerSeries.map (Nat.castRingHom ℚ) catalanSeries)
def form (a d : S) : S := a * d⁻¹ * cat (X^3 * (a*d⁻¹)^2)

lemma cat_eq (t : S) (ht : constantCoeff t = 0) : cat t ^ 2 * t + 1 = cat t := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_X, map_one] at h
  have hs := HasSubst.of_constantCoeff_zero' ht
  have one : subst t (1 : S) = 1 := by rw [← coe_substAlgHom hs, map_one]
  have k := congrArg (subst t) h
  rw [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, one] at k
  exact k

lemma form_eq (a d : S) (hd : constantCoeff d = 1) :
    d * form a d = a + X^3*a*(form a d)^2 := by
  have h := cat_eq (X^3 * (a*d⁻¹)^2) (by simp)
  have he : d * (a*d⁻¹) = a := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel d (by simp [hd]), mul_one]
  unfold form
  rw [← mul_assoc, he]
  exact (congrArg (a * ·) h).symm.trans (by ring)

def base (r : ℚ) (g : S) : S :=
  1 - (1 - C (r-1)*X) * (num r)⁻¹ * X - X^2 - X^3*g

def Solves (r : ℚ) (g : S) : Prop := g = (base r g)⁻¹

lemma clear_base (r : ℚ) (g : S) :
    num r * base r g = den r - X^3 * num r * g := by
  have hn := PowerSeries.mul_inv_cancel (num r) (by simp [num])
  unfold base
  rw [mul_sub, mul_sub, mul_sub, mul_one, ← mul_assoc (num r),
      mul_left_comm (num r) (1 - _), hn]
  simp only [den, num, map_add, map_sub, map_one, map_ofNat]
  ring

lemma solves_iff (r : ℚ) (g : S) :
    Solves r g ↔ den r * g = num r + X^3 * num r * g^2 := by
  have u : IsUnit (num r) := isUnit_iff_constantCoeff.mpr (by simp [num])
  unfold Solves
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [base]), ← u.mul_right_inj]
  rw [mul_one, mul_comm g, ← mul_assoc, clear_base, sub_mul, sub_eq_iff_eq_add]
  ring_nf

theorem solution (r : ℚ) (g : S) : Solves r g ↔ g = form (num r) (den r) := by
  rw [solves_iff]
  have h := form_eq (num r) (den r) (by simp [den])
  constructor
  · intro hg
    let f := form (num r) (den r)
    have u : IsUnit (den r - X^3 * num r * (g+f)) :=
      isUnit_iff_constantCoeff.mpr (by simp [den])
    apply u.mul_right_inj.mp
    change _ = _ * f
    change den r * f = num r + X^3 * num r * f^2 at h
    rw [sub_mul, sub_mul, hg, h]
    ring
  · rintro rfl
    exact h

theorem printed_iff (r : ℚ) : Solves r (form (num r) (printed r)) ↔ r = -1 := by
  constructor
  · intro hs
    let g := form (num r) (printed r)
    have h : printed r * g = den r * g :=
      (form_eq (num r) (printed r) (by simp [printed])).trans ((solves_iff r g).mp hs).symm
    have hg : g ≠ 0 := by
      intro hz
      have hh := (solves_iff r g).mp hs
      rw [hz] at hh
      simpa [num, eq_comm] using congrArg constantCoeff hh
    have hd := mul_right_cancel₀ hg h
    have hz : (2 : S) * C (r+1) * X = 0 := by
      calc
        _ = printed r - den r := by unfold printed den; ring
        _ = 0 := sub_eq_zero.mpr hd
    have hc := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right X_ne_zero)).resolve_left
      (by
        intro he
        rw [← one_add_one_eq_two] at he
        have hq : (1 : ℚ) + 1 = 0 := by simpa only [map_add, map_one, map_zero] using congrArg constantCoeff he
        rw [one_add_one_eq_two] at hq
        exact two_ne_zero hq)
    have hr : r+1 = 0 := by simpa using congrArg constantCoeff hc
    exact eq_neg_of_add_eq_zero_left hr
  · rintro rfl
    rw [solution]
    simp [printed, den]

end Barry

#print axioms Barry.solution
#print axioms Barry.printed_iff
