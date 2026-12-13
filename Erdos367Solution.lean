module

public import Solution
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive radicals and Erdős 367(i)

The definitions of rad, F and RadLB follow Scott D. Hughes (2026, Apache-2.0).
B and the last statement follow The Formal Conjectures Authors (2026, Apache-2.0).
See README.md for the exact source revisions and changes.
-/

@[expose] public section
noncomputable section
open Asymptotics Filter Real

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

open Polynomial

private theorem degree_block (k : ℕ) : (block k).natDegree = k := by
  rw [block, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private theorem separable_block (k : ℕ) :
    ((block k).map (Int.castRingHom ℚ)).Separable := by
  simp only [block, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  apply separable_prod_X_sub_C_iff'.mpr
  intro x _ y _ h
  simpa using h

private theorem block_eval (k n : ℕ) :
    EffectiveGranville.homEval (block k) (k + 1) n 1 = (F k n : ℤ) := by
  calc
    _ = (block k).eval (n : ℤ) := by
      rw [eval_eq_sum, Polynomial.sum_def]
      simp [EffectiveGranville.homEval]
    _ = _ := by simp [block, eval_prod, F, sub_neg_eq_add]

private theorem F_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < F k n :=
  Finset.prod_pos fun _ _ => by omega

private theorem rad_pos (m : ℕ) : 0 < rad m := by
  rw [rad, Nat.support_factorization]
  exact Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Homogenizing to degree k + 1 contributes one simple zero at infinity. -/
private theorem log_radical (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (hn : 1 ≤ n) :
    ((k : ℝ) - 1 - ε) * log n < log (rad (F k n)) + loss k ε := by
  have hm : (block k).Monic := monic_prod_X_sub_C (fun i : ℕ => -(i : ℤ)) _
  have hv : EffectiveGranville.homEval (block k) (k + 1) n 1 ≠ 0 := by
    rw [block_eval]
    exact_mod_cast (F_pos k hn).ne'
  have h := EffectiveGranville.effective_granville_additive (block k) (k + 1)
    hm.isPrimitive (separable_block k) (by rw [degree_block]; omega)
    (by rw [degree_block]) (by omega) (min ε 1) (by positivity)
    (min_le_right _ _) n 1 isCoprime_one_right hv
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : EffectiveGranville.H n 1 = log n := by
    simp [EffectiveGranville.H, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), max_eq_left hn']
  rw [hH, block_eval, Int.natAbs_natCast] at h
  rw [rad, Nat.support_factorization]
  apply lt_of_le_of_lt _ h
  apply mul_le_mul_of_nonneg_right _ (log_nonneg hn')
  push_cast
  linarith [min_le_left ε 1]

/-- The explicit constant exp(−loss) works for every n ≥ 1, including length one. -/
theorem radical_consecutive_product_lower (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    0 < exp (-loss k ε) ∧ ∀ n : ℕ, 1 ≤ n →
      (rad (F k n) : ℝ) ≥ exp (-loss k ε) * (n : ℝ) ^ ((k : ℝ) - 1 - ε) := by
  refine ⟨exp_pos _, fun n hn => ?_⟩
  have hr : (0 : ℝ) < rad (F k n) := by exact_mod_cast rad_pos _
  rw [ge_iff_le, rpow_def_of_pos (by positivity), ← exp_add, ← le_log_iff_exp_le hr]
  linarith only [log_radical k hk ε hε n hn, mul_comm (log (n : ℝ)) ((k : ℝ) - 1 - ε)]

/-- Discharge LeanPool's hypothesis for every positive length. -/
theorem radLB (k : ℕ) (hk : 1 ≤ k) : RadLB k :=
  fun ε hε => ⟨_, radical_consecutive_product_lower k hk ε hε⟩

end GeneralK

namespace Erdos367
open GeneralK

/-- The r-full part retains each whole prime power whose exponent is at least r. -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

private theorem B_pos (m : ℕ) : 0 < B 2 m := by
  rw [B, Nat.support_factorization]
  exact Finset.prod_pos fun _ h => pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos _

private theorem valuation (s : Finset ℕ) (a : ℕ → ℕ) (hp : ∀ p ∈ s, Nat.Prime p) (p : ℕ) :
    (∏ q ∈ s, q ^ a q).factorization p = if p ∈ s then a p else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hp q hq).ne_zero)]
  apply Eq.trans _ (Finset.sum_ite_eq' s p a)
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.factorization_pow, (hp q hq).factorization, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split <;> simp

private theorem B_val (m p : ℕ) :
    (B 2 m).factorization p = if 2 ≤ m.factorization p then m.factorization p else 0 := by
  rw [B, Nat.support_factorization, valuation _ _ (fun _ h =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)]
  simp only [Finset.mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
  split_ifs <;> omega

/-- Retaining exponents before multiplying gives a divisor of the full part
of the product, even when the factors share primes. -/
theorem prod_B_dvd (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) :
    (∏ m ∈ s, B 2 m) ∣ B 2 (∏ m ∈ s, m) := by
  apply (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr fun m _ => (B_pos m).ne') (B_pos _).ne').mp
  intro p
  rw [Nat.factorization_prod_apply (fun m _ => (B_pos m).ne'), B_val,
    Nat.factorization_prod_apply hs]
  split
  · exact Finset.sum_le_sum fun m _ => by rw [B_val]; split <;> omega
  · rw [Finset.sum_eq_zero]
    intro m hm
    have h := Finset.single_le_sum (f := fun i : ℕ => i.factorization p)
      (fun _ _ => Nat.zero_le _) hm
    rw [B_val, ite_eq_right (by omega)]

private theorem rad_dvd (m : ℕ) : rad m ∣ m := by
  rw [rad, Nat.support_factorization]
  exact Nat.prod_primeFactors_dvd m

/-- Each retained exponent v satisfies v ≤ 2(v − 1). -/
theorem B_le_square (m : ℕ) (hm : 0 < m) : B 2 m ≤ (m / rad m) ^ 2 := by
  have hp := pow_pos (Nat.div_pos (Nat.le_of_dvd hm (rad_dvd m)) (rad_pos m)) 2
  apply Nat.le_of_dvd hp
  apply (Nat.factorization_le_iff_dvd (B_pos _).ne' hp.ne').mp
  intro p
  have hr : (rad m).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
    simpa only [rad, Nat.support_factorization, pow_one] using
      valuation m.primeFactors (fun _ => 1) (fun _ h => Nat.prime_of_mem_primeFactors h) p
  rw [B_val, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_div (rad_dvd m), Finsupp.tsub_apply, hr]
  split_ifs <;> omega

private theorem prod_B_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∏ m ∈ Finset.Ico n (n + k), B 2 m) ≤ (F k n / rad (F k n)) ^ 2 := by
  have h := Nat.le_of_dvd (B_pos _) (prod_B_dvd (Finset.Ico n (n + k))
    (fun m hm => by have := (Finset.mem_Ico.mp hm).1; omega))
  have he : (∏ m ∈ Finset.Ico n (n + k), m) = F k n := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, F]
  rw [he] at h
  exact h.trans (B_le_square _ (F_pos k hn))

private theorem log_F_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    log (F k n) ≤ (k : ℝ) * (log k + log n) := by
  have h : F k n ≤ (k * n) ^ k := by
    calc
      _ ≤ ∏ _ ∈ Finset.range k, k * n := by
        refine Finset.prod_le_prod fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        nlinarith
      _ = _ := by simp
  have h' := log_le_log (Nat.cast_pos.mpr (F_pos k hn)) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow, log_pow, Nat.cast_mul, log_mul (by positivity) (by positivity)] at h'
  exact h'

private theorem D_pos (k n : ℕ) : (0 : ℝ) < (∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) :=
  Nat.cast_pos.mpr (Finset.prod_pos fun m _ => B_pos m)

/-- Logarithm of the effective multiplier for the product of powerful parts. -/
def logMultiplier (k : ℕ) (ε : ℝ) : ℝ := ((2 : ℕ) : ℝ) * ((k : ℝ) * log k + loss k ε)

private theorem log_prod_le (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (hn : 1 ≤ n) :
    log ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ) ≤
      logMultiplier k ε + (2 + 2 * ε) * log n := by
  have h := log_le_log (D_pos k n) (Nat.cast_le.mpr (prod_B_le hn k))
  have hr : (0 : ℝ) < rad (F k n) := Nat.cast_pos.mpr (rad_pos (F k n))
  have hf : (0 : ℝ) < F k n := Nat.cast_pos.mpr (F_pos k hn)
  rw [Nat.cast_pow, log_pow, Nat.cast_div (rad_dvd _) hr.ne', log_div hf.ne' hr.ne'] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold logMultiplier
  norm_num only [Nat.cast_ofNat]
  linarith only [h, log_F_le k hk n hn, log_radical k hk ε hε n hn]

/-- A positive explicit multiplier valid on the whole positive half-line. -/
theorem powerful_part_product_effective_upper (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    0 < exp (logMultiplier k ε) ∧ ∀ n : ℕ, 1 ≤ n →
      ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ) ≤
        exp (logMultiplier k ε) * (n : ℝ) ^ (2 + 2 * ε) := by
  refine ⟨exp_pos _, fun n hn => ?_⟩
  rw [rpow_def_of_pos (by positivity), ← exp_add, ← log_le_iff_le_exp (D_pos k n),
    mul_comm (log (n : ℝ))]
  exact log_prod_le k hk ε hε n hn

/-- The nonnegative excess over exponent two, set to zero below two. -/
def excess (k n : ℕ) : ℝ :=
  if 2 ≤ n then
    max 0 (log ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ) / log n - 2)
  else 0

private theorem excess_small (k : ℕ) (hk : 1 ≤ k) :
    excess k =o[atTop] (1 : ℕ → ℝ) := by
  apply isLittleO_iff.mpr
  intro c hc
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop (logMultiplier k (c / 4) / (c / 2)))] with n hn h
  have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  have hc' := (div_le_iff₀ (by positivity : 0 < c / 2)).mp h
  rw [Real.norm_eq_abs, excess, ite_eq_left hn, abs_of_nonneg (le_max_left _ _),
    Pi.one_apply, norm_one, mul_one]
  apply max_le hc.le
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hl).mpr
  linarith only [hc', log_prod_le k hk (c / 4) (by positivity) n (by omega)]

/-- Erdős problem 367(i), with the quantifier order of Formal Conjectures. -/
theorem erdos_367.parts.i : ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  intro k hk
  refine ⟨excess k, excess_small k hk, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  rw [rpow_def_of_pos (by positivity), ← log_le_iff_le_exp (D_pos k n),
    mul_comm, ← div_le_iff₀ hl, add_comm (2 : ℝ), ← sub_le_iff_le_add, excess, ite_eq_left hn]
  exact le_max_right _ _

end Erdos367
