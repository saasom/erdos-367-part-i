module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Consecutive radicals and Erdős 367(i)

The definitions of rad, F and RadLB follow Scott D. Hughes (2026, Apache-2.0).
B and the last statement follow The Formal Conjectures Authors (2026, Apache-2.0).
See README.md for the exact source revisions and changes.
-/

@[expose] public section
noncomputable section
open Asymptotics Filter Real

namespace EffectiveGranville
namespace Bounds

/-- 10⁴ times m, where the theorems take m = ⌈1/ε⌉₊. -/
def E (m : ℕ) : ℕ := 10^4 * m
/-- Power of two with exponent 10¹⁰ times the degree times E. -/
def s (d m : ℕ) : ℕ := 2^(10^10 * d * E m)
/-- Apply the base-two exponential twice to the square of s. -/
def L (d m : ℕ) : ℕ := 2^(2^(s d m ^ 2))
/-- The 200th power of L. -/
def S (d m : ℕ) : ℕ := L d m ^ 200
/-- Power of two with exponent the ceiling of twice the triple exponential of S. -/
def k (d m : ℕ) : ℕ := 2^⌈2 * exp (exp (exp (S d m)))⌉₊
/-- The square of k. -/
def Q (d m : ℕ) : ℕ := k d m ^ 2
/-- The square of Q times the ceiling of the natural exponential of k. -/
def n (d m : ℕ) : ℕ := Q d m ^ 2 * ⌈exp (k d m)⌉₊

end Bounds

/-- The height multiplier, given by the double natural exponential of Bounds.n. -/
def granvilleCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

/-- Sum of the absolute values of the integer coefficients. -/
def coeffNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- One plus the natural logarithm of the coefficient norm. -/
def height (f : Polynomial ℤ) : ℝ := 1 + log (coeffNorm f)

end EffectiveGranville

namespace GeneralK

/-- Product of the distinct prime factors, with the empty product equal to one. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.factorization.support, p

/-- The block of length k starting at n, multiplied out. -/
def F (k n : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

/-- LeanPool's lower bound with one positive constant per positive slack. -/
def RadLB (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n →
      (rad (F k n) : ℝ) ≥ C * (n : ℝ) ^ ((k : ℝ) - 1 - ε)

open Polynomial in
/-- The monic polynomial with roots 0, −1, …, −(k−1). -/
def block (k : ℕ) : Polynomial ℤ := ∏ i ∈ Finset.range k, (X - C (-(i : ℤ)))

/-- Additive loss for the degree-(k+1) form at the clipped slack. -/
def loss (k : ℕ) (ε : ℝ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * EffectiveGranville.height (block k) *
    EffectiveGranville.granvilleCutoff (k + 1) ⌈1 / min ε 1⌉₊

/-- The explicit constant exp(−loss) works for every n ≥ 1, including length one. -/
theorem radical_consecutive_product_lower (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    0 < exp (-loss k ε) ∧ ∀ n : ℕ, 1 ≤ n →
      (rad (F k n) : ℝ) ≥ exp (-loss k ε) * (n : ℝ) ^ ((k : ℝ) - 1 - ε) := by
  sorry

/-- Discharge LeanPool's hypothesis for every positive length. -/
theorem radLB (k : ℕ) (hk : 1 ≤ k) : RadLB k :=
  by sorry

end GeneralK

namespace Erdos367
open GeneralK

/-- The r-full part retains each whole prime power whose exponent is at least r. -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

/-- Logarithm of the effective multiplier for the product of powerful parts. -/
def logMultiplier (k : ℕ) (ε : ℝ) : ℝ := ((2 : ℕ) : ℝ) * ((k : ℝ) * log k + loss k ε)

/-- A positive explicit multiplier valid on the whole positive half-line. -/
theorem powerful_part_product_effective_upper (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    0 < exp (logMultiplier k ε) ∧ ∀ n : ℕ, 1 ≤ n →
      ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ) ≤
        exp (logMultiplier k ε) * (n : ℝ) ^ (2 + 2 * ε) := by
  sorry

/-- Erdős problem 367(i), with the quantifier order of Formal Conjectures. -/
theorem erdos_367.parts.i : ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  sorry

end Erdos367
