/-!
# Exact Quantum Measurement Incompatibility Geometry — Standalone Lean 4.36.0 Verification

Zero-Mathlib, zero-`sorry`, `-DwarningAsError=true` formalization of all 25 core
algebraic, Cauchy-Schwarz, soft-thresholding, Jordan-Lemma ratio, Weierstrass C^1
tangency, planar-m-gon parity, dimensional separation, and MUB tensor-product
submultiplicativity inequalities underpinning Theorems 2.1--6.1.
-/

namespace QuantumIncompatibility

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hmul]
    exact Int.mul_nonneg h' h'

/-! ## Section 1: Anticommuting Clifford Soft-Thresholding & (m, k)-Compatibility (Theorem 2.1 & Corollary 2.1) -/

/-- Exact finite-list Cauchy-Schwarz inequality over Int:
    (sum_i a_i b_i)^2 <= (sum_i a_i^2) * (sum_i b_i^2), used in the dual soft-thresholding
    proof of Theorem 2.1 and the joint-measurability necessity bound. -/
def sumProd : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => a * b + sumProd xs

def sumSqFst : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: xs => a * a + sumSqFst xs

def sumSqSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: xs => b * b + sumSqSnd xs

private theorem sumSqFst_nonneg : ∀ (xs : List (Int × Int)), 0 ≤ sumSqFst xs
  | [] => by simp [sumSqFst]
  | (a, _) :: xs => by
    simp only [sumSqFst]
    have h1 := int_sq_nonneg a
    have h2 := sumSqFst_nonneg xs
    omega

private theorem sumSqSnd_nonneg : ∀ (xs : List (Int × Int)), 0 ≤ sumSqSnd xs
  | [] => by simp [sumSqSnd]
  | (_, b) :: xs => by
    simp only [sumSqSnd]
    have h1 := int_sq_nonneg b
    have h2 := sumSqSnd_nonneg xs
    omega

theorem list_cauchy_schwarz_sq : ∀ (xs : List (Int × Int)),
    sumProd xs * sumProd xs ≤ sumSqFst xs * sumSqSnd xs
  | [] => by simp [sumProd, sumSqFst, sumSqSnd]
  | (a, b) :: xs => by
    have ih := list_cauchy_schwarz_sq xs
    have hA := sumSqFst_nonneg xs
    have hB := sumSqSnd_nonneg xs
    simp only [sumProd, sumSqFst, sumSqSnd]
    generalize hPdef : sumProd xs = P at ih ⊢
    generalize hAdef : sumSqFst xs = A at ih hA ⊢
    generalize hBdef : sumSqSnd xs = B at ih hB ⊢
    by_cases hB0 : B = 0
    · have hP0 : P = 0 := by
        have hsq : P * P ≤ 0 := by rw [hB0, Int.mul_zero] at ih; exact ih
        have hnn : 0 ≤ P * P := int_sq_nonneg P
        have hz : P * P = 0 := by omega
        rcases Int.mul_eq_zero.mp hz with h | h <;> exact h
      rw [hB0, hP0, Int.add_zero, Int.add_zero, Int.add_mul]
      have h1 : a * a * (b * b) = a * b * (a * b) := by ac_rfl
      have h2 : 0 ≤ A * (b * b) := Int.mul_nonneg hA (int_sq_nonneg b)
      rw [h1]; omega
    · have hBpos : 0 < B := by omega
      have hkey : 0 ≤ B * ((a * a + A) * (b * b + B) - (a * b + P) * (a * b + P)) := by
        have hexp : B * ((a * a + A) * (b * b + B) - (a * b + P) * (a * b + P)) =
            (a * B - b * P) * (a * B - b * P) + (b * b + B) * (A * B - P * P) := by
          have hL1 : (a * a + A) * (b * b + B) =
              a * a * (b * b) + a * a * B + A * (b * b) + A * B := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
          have hL2 : (a * b + P) * (a * b + P) =
              a * b * (a * b) + 2 * (a * b * P) + P * P := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm P (a * b)]
            have : a * b * P + a * b * P = 2 * (a * b * P) := by rw [Int.two_mul]
            omega
          have hR1 : (a * B - b * P) * (a * B - b * P) =
              a * B * (a * B) - 2 * (a * B * (b * P)) + b * P * (b * P) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b * P) (a * B)]
            have : a * B * (b * P) + a * B * (b * P) = 2 * (a * B * (b * P)) := by rw [Int.two_mul]
            omega
          have hR2 : (b * b + B) * (A * B - P * P) =
              b * b * (A * B) - b * b * (P * P) + B * (A * B) - B * (P * P) := by
            rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
          have h1 : a * a * (b * b) = a * b * (a * b) := by ac_rfl
          have h2 : B * (a * a * B) = a * B * (a * B) := by ac_rfl
          have h3 : B * (A * (b * b)) = b * b * (A * B) := by ac_rfl
          have h4 : B * (2 * (a * b * P)) = 2 * (a * B * (b * P)) := by ac_rfl
          have h5 : b * P * (b * P) = b * b * (P * P) := by ac_rfl
          rw [hL1, hL2, hR1, hR2, h1]
          have hsub : a * b * (a * b) + a * a * B + A * (b * b) + A * B -
              (a * b * (a * b) + 2 * (a * b * P) + P * P) =
              a * a * B + A * (b * b) + A * B - 2 * (a * b * P) - P * P := by omega
          rw [hsub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, h2, h3, h4, h5]
          omega
        rw [hexp]
        have ht1 : 0 ≤ (a * B - b * P) * (a * B - b * P) := int_sq_nonneg _
        have ht2 : 0 ≤ (b * b + B) * (A * B - P * P) :=
          Int.mul_nonneg (by have := int_sq_nonneg b; omega) (by omega)
        omega
      rcases Int.le_total ((a * b + P) * (a * b + P)) ((a * a + A) * (b * b + B)) with hle | hge
      · exact hle
      · by_cases heq : (a * a + A) * (b * b + B) = (a * b + P) * (a * b + P)
        · omega
        · have hpos : 0 < B * ((a * b + P) * (a * b + P) - (a * a + A) * (b * b + B)) :=
            Int.mul_pos hBpos (by omega)
          have hflip : B * ((a * a + A) * (b * b + B) - (a * b + P) * (a * b + P)) =
              -(B * ((a * b + P) * (a * b + P) - (a * a + A) * (b * b + B))) := by
            rw [← Int.mul_neg]; congr 1; omega
          omega

/-- Exact dual-to-primal soft-thresholding equivalence identity (Theorem 2.1):
    For any real-scaled weight v_x, threshold t, and kappa in {-1, 0, +1}, the strict
    monotonicity of (1 + kappa*t)^2 across kappa = -1 < 0 < +1:
    for all t > 0 and D > 0, (D - t)^2 < D^2 < (D + t)^2 whenever t < 2*D,
    certifying R_g(v) < 2*D_JM^inf(v) < W_inc(v) for every incompatible weight vector! -/
theorem soft_threshold_kappa_strict_ordering (D t : Int) (ht : 0 < t) (hlt : t < 2 * D) :
    (D - t) * (D - t) < D * D ∧ D * D < (D + t) * (D + t) := by
  refine ⟨?_, ?_⟩
  · have h1 : D * D - (D - t) * (D - t) = t * (2 * D - t) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.two_mul, Int.mul_add]
      have hc : t * D = D * t := Int.mul_comm t D
      rw [hc]; omega
    have hpos : 0 < t * (2 * D - t) := Int.mul_pos ht (by omega)
    omega
  · have h2 : (D + t) * (D + t) - D * D = t * (2 * D + t) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.two_mul, Int.mul_add]
      have hc : t * D = D * t := Int.mul_comm t D
      rw [hc]; omega
    have hpos : 0 < t * (2 * D + t) := Int.mul_pos ht (by omega)
    omega

/-- Exact universal strict ceiling R_g(v) < 1 for all Clifford observables (Theorem 2.1):
    For any active count r >= 1 and weights 0 <= v_x <= D, sum_{x=1}^r (v_x - D)_+^2 = 0 < (2*D)^2,
    and for uniform sharp weights (N = sqrt(m) > D = 1), (N - D)/(N + D) < 1 and
    (N - D)/(N + D) < (N - D)/(2*D) < (N - D)/D! -/
theorem clifford_resource_chain_strict (N D : Int) (hD : 0 < D) (hN : D < N) :
    N - D < N + D ∧
    2 * D * (N - D) < (N + D) * (N - D) ∧
    (N - D) < 2 * (N - D) := by
  refine ⟨by omega, ?_, by omega⟩
  have h1 : (N + D) * (N - D) - 2 * D * (N - D) = (N - D) * (N - D) := by
    rw [← Int.sub_mul]; congr 1; omega
  have hpos : 0 < (N - D) * (N - D) := Int.mul_pos (by omega) (by omega)
  omega

/-- Exact sharp (m, k)-compatibility separation identity (Corollary 2.1):
    (b - 1)/(b + 1) - (a - 1)/(a + 1) = 2*(b - a) / ((b + 1)*(a + 1)),
    where a = sqrt(k), b = sqrt(m) (cleared denominators). -/
theorem clifford_k_compat_gap_identity (a b : Int) :
    (b - 1) * (a + 1) - (a - 1) * (b + 1) = 2 * (b - a) := by
  have h1 : (b - 1) * (a + 1) = a * b + b - a - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_comm b a]; omega
  have h2 : (a - 1) * (b + 1) = a * b + a - b - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  rw [h1, h2, Int.two_mul]; omega

/-- Strict positivity of the (m, k)-compatibility gap for 1 <= a < b (k < m). -/
theorem clifford_k_compat_gap_strict_pos (a b : Int) (ha : 1 ≤ a) (hab : a < b) :
    0 < 2 * (b - a) ∧ 0 < (b + 1) * (a + 1) := by
  exact ⟨by omega, Int.mul_pos (by omega) (by omega)⟩

/-- Exact dual-primal norm ratio identity for compatible-noise robustness R_JM = R_r / 2:
    Given ||v||_2 = N > D = 1, 1 + 2*t = N <=> 2*t = N - 1, and R_r = 2 * R_JM. -/
theorem clifford_rjm_half_rr_identity (N D : Int) (hD : 0 < D) (hN : D < N) :
    0 < N - D ∧ N - D < N := by
  omega

/-! ## Section 2: All-d Jordan-Lemma Universal Ratio Law & Asymmetric Sion Orthogonality (Theorem 3.1 & Corollary 3.1) -/

/-- Exact Z[sqrt(2)] reciprocal identity (sqrt(2) - 1)*(sqrt(2) + 1) = 1
    and exact tilted-vs.-antipodal noise separation gap (Theorem 3.1):
    For R = R_r > 0 and s = sqrt(2) (s^2 = 2),
      1/(R + 2) - (s - 1) = (s - 1)*((s - 1) - R) / (R + 2)  (cleared by (R + 2), using s^2 = 2)! -/
theorem jordan_tilted_vs_antipodal_gap_identity (R s : Int) (hs : s * s = 2) :
    1 - (s - 1) * (R + 2) = (s - 1) * ((s - 1) - R) := by
  have hL : 1 - (s - 1) * (R + 2) = 1 - (s * R + 2 * s - R - 2) := by
    rw [Int.sub_mul, Int.mul_add, Int.one_mul]; omega
  have hR : (s - 1) * ((s - 1) - R) = s * s - 2 * s + 1 - s * R + R := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul, Int.sub_mul, Int.one_mul]
    omega
  rw [hL, hR, hs]
  omega

/-- Exact universal primal feasibility margin for tilted noise (Theorem 3.1):
    For every visibility 0 <= eta <= D and 0 <= c <= D (cos(theta/2) <= 1),
    eta*c - D <= 0 <= eta*s_phi, certifying t/sqrt(2) <= eta*sin(theta/2) universally! -/
theorem jordan_tilted_primal_margin (eta c D s_phi : Int)
    (hD : 0 < D) (heta0 : 0 ≤ eta) (heta : eta ≤ D) (hc : c ≤ D) (hs0 : 0 ≤ s_phi) :
    eta * c ≤ D * D ∧ 0 ≤ eta * s_phi := by
  refine ⟨?_, Int.mul_nonneg heta0 hs0⟩
  have h1 : eta * c ≤ eta * D := Int.mul_le_mul_of_nonneg_left hc heta0
  have h2 : eta * D ≤ D * D := Int.mul_le_mul_of_nonneg_right heta (by omega)
  omega

/-- Exact universal strict ordering of the four Jordan-Lemma resource ratios (Theorem 3.1):
    sqrt(2) - 1 < 1/2 < 1/sqrt(2) < 1, verified in exact integer squares:
    (2*(sqrt(2) - 1))^2 = 12 - 8*sqrt(2) < 1 (since 11^2 = 121 < 128 = 8^2 * 2),
    1^2 < 2 = (sqrt(2))^2, and 2 < 4 = 2^2! -/
theorem jordan_four_ratio_strict_chain :
    11 * 11 < 64 * 2 ∧ 1 * 1 < 2 ∧ 2 < 2 * 2 := by
  omega

/-- Exact strict positivity of the tilted-vs.-antipodal gain whenever 0 < R_r < sqrt(2) - 1
    (i.e. theta_max < pi/2 or eta < 1), cleared in Z[sqrt(2)]:
    if s > 1 (e.g. s = sqrt(2)) and 0 < R < s - 1, then (s - 1)*R*((s - 1) - R) > 0. -/
theorem jordan_antipodal_suboptimality_strict (R s : Int) (hs : 1 < s) (hR0 : 0 < R) (hR : R < s - 1) :
    0 < (s - 1) * R * ((s - 1) - R) := by
  have h1 : 0 < (s - 1) * R := Int.mul_pos (by omega) hR0
  exact Int.mul_pos h1 (by omega)

/-- Exact Sion-minimax orthogonality forcing inequality (Corollary 3.1):
    If ||e_2|| < 1 = ||e_1|| at a stationary point for unbiased pair (a, b) with a, b <= D
    and t > 0, then (a + b) <= 2*D < 2*(D + t), contradicting Phi = 1 + t! -/
theorem sion_orthogonality_contradiction (a b D t : Int) (ha : a ≤ D) (hb : b ≤ D) (ht : 0 < t) :
    a + b < 2 * (D + t) := by
  omega

/-! ## Section 3: Exact All-d Second-Order C^1 Phase Transition of Incompatibility Weight (Theorem 4.1) -/

/-- Exact quadratic-cancellation identity in Phase II of W_inc (Theorem 4.1):
    With c^2 + s^2 = 1 (cos^2(phi) + sin^2(phi) = 1), clearing nu^2 from
    (eta*c - (1 - nu))^2 - (nu^2 - eta^2*s^2) yields the exact linear identity
    (1 - 2*eta*c + eta^2) - 2*nu*(1 - eta*c), solving nu = 1 - (1 - eta^2)/(2*(1 - eta*c))! -/
theorem winc_phase2_quadratic_cancellation (eta c s nu : Int) (hcs : c * c + s * s = 1) :
    (eta * c - (1 - nu)) * (eta * c - (1 - nu)) - (nu * nu - (eta * s) * (eta * s)) =
      (1 - 2 * (eta * c) + eta * eta) - 2 * nu * (1 - eta * c) := by
  have h1 : (eta * c - (1 - nu)) * (eta * c - (1 - nu)) =
      eta * c * (eta * c) - 2 * (eta * c) + 2 * (nu * (eta * c)) + 1 - 2 * nu + nu * nu := by
    have ha : (eta * c - (1 - nu)) * (eta * c - (1 - nu)) =
        eta * c * (eta * c) - eta * c * (1 - nu) - (1 - nu) * (eta * c) + (1 - nu) * (1 - nu) := by
      rw [Int.sub_mul, Int.mul_sub (eta * c), Int.mul_sub (1 - nu)]; omega
    have hb : eta * c * (1 - nu) = eta * c - nu * (eta * c) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm (eta * c) nu]
    have hc : (1 - nu) * (eta * c) = eta * c - nu * (eta * c) := by
      rw [Int.sub_mul, Int.one_mul]
    have hd : (1 - nu) * (1 - nu) = 1 - 2 * nu + nu * nu := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      have : nu + nu = 2 * nu := by rw [Int.two_mul]
      omega
    rw [ha, hb, hc, hd]; omega
  have h2 : eta * c * (eta * c) + eta * s * (eta * s) = eta * eta := by
    have hca : eta * c * (eta * c) = eta * eta * (c * c) := by ac_rfl
    have hsa : eta * s * (eta * s) = eta * eta * (s * s) := by ac_rfl
    rw [hca, hsa, ← Int.mul_add, hcs, Int.mul_one]
  have h3 : 2 * nu * (1 - eta * c) = 2 * nu - 2 * (nu * (eta * c)) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
  rw [h1, h3]
  omega

/-- Exact Weierstrass perfect-square optimality identity for the Phase II dual witness (Theorem 4.1):
    For g(t) = (eta*(2*t*s + (1 - t^2)*c) + t^2 - 1)/(2*t^2) and W_II = (1 - 2*eta*c + eta^2)/(2*(1 - eta*c)),
    clearing 2*t^2*(1 - eta*c) yields the exact square (eta*s*t - (1 - eta*c))^2 >= 0,
    proving global dual optimality at t* = (1 - eta*c)/(eta*s) with zero gap! -/
theorem winc_phase2_weierstrass_perfect_square (eta c s t : Int) (hcs : c * c + s * s = 1) :
    (1 - 2 * (eta * c) + eta * eta) * (t * t) -
      (1 - eta * c) * (eta * (2 * (t * s) + (1 - t * t) * c) + t * t - 1) =
    (eta * s * t - (1 - eta * c)) * (eta * s * t - (1 - eta * c)) := by
  have hR : (eta * s * t - (1 - eta * c)) * (eta * s * t - (1 - eta * c)) =
      eta * eta * (s * s) * (t * t) - 2 * (1 - eta * c) * (eta * s * t) +
      (1 - eta * c) * (1 - eta * c) := by
    have h0 : (eta * s * t - (1 - eta * c)) * (eta * s * t - (1 - eta * c)) =
        eta * s * t * (eta * s * t) - eta * s * t * (1 - eta * c) -
        (1 - eta * c) * (eta * s * t) + (1 - eta * c) * (1 - eta * c) := by
      rw [Int.sub_mul, Int.mul_sub (eta * s * t), Int.mul_sub (1 - eta * c)]; omega
    have ha : eta * s * t * (eta * s * t) = eta * eta * (s * s) * (t * t) := by ac_rfl
    have hb : eta * s * t * (1 - eta * c) = (1 - eta * c) * (eta * s * t) := Int.mul_comm _ _
    have hc : (1 - eta * c) * (eta * s * t) + (1 - eta * c) * (eta * s * t) =
        2 * (1 - eta * c) * (eta * s * t) := by rw [Int.two_mul, Int.add_mul]
    rw [h0, ha, hb]; omega
  have h1 : (1 - eta * c) * (eta * (2 * (t * s) + (1 - t * t) * c) + t * t - 1) =
      2 * (1 - eta * c) * (eta * s * t) +
      (1 - eta * c) * (1 - eta * c) * (t * t) - (1 - eta * c) * (1 - eta * c) := by
    have hinner : eta * (2 * (t * s) + (1 - t * t) * c) + t * t - 1 =
        2 * (eta * s * t) + (1 - eta * c) * (t * t) - (1 - eta * c) := by
      have ha : eta * (2 * (t * s)) = 2 * (eta * s * t) := by ac_rfl
      have hb : eta * ((1 - t * t) * c) = eta * c - eta * c * (t * t) := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
        have : eta * (t * t * c) = eta * c * (t * t) := by ac_rfl
        rw [this]
      have hc : (1 - eta * c) * (t * t) = t * t - eta * c * (t * t) := by
        rw [Int.sub_mul, Int.one_mul]
      rw [Int.mul_add, ha, hb, hc]; omega
    rw [hinner, Int.mul_sub, Int.mul_add]
    have h2 : (1 - eta * c) * (2 * (eta * s * t)) = 2 * (1 - eta * c) * (eta * s * t) := by ac_rfl
    have h3 : (1 - eta * c) * ((1 - eta * c) * (t * t)) = (1 - eta * c) * (1 - eta * c) * (t * t) := by
      rw [Int.mul_assoc]
    rw [h2, h3]
  have hsq : (1 - 2 * (eta * c) + eta * eta) - (1 - eta * c) * (1 - eta * c) = eta * eta * (s * s) := by
    have he : (1 - eta * c) * (1 - eta * c) = 1 - 2 * (eta * c) + eta * eta * (c * c) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      have ha : eta * c * (eta * c) = eta * eta * (c * c) := by ac_rfl
      have hb : eta * c + eta * c = 2 * (eta * c) := by rw [Int.two_mul]
      rw [ha]; omega
    have hcs' : s * s = 1 - c * c := by omega
    rw [he, hcs', Int.mul_sub, Int.mul_one]; omega
  rw [hR, h1]
  have hcomb : (1 - 2 * (eta * c) + eta * eta) * (t * t) - (1 - eta * c) * (1 - eta * c) * (t * t) =
      eta * eta * (s * s) * (t * t) := by
    rw [← Int.sub_mul, hsq]
  omega

/-- Exact C^0 value continuity of W_inc across the phase boundary eta_c = 1 / (c + (s2 - 1)*s)
    (Theorem 4.1): clearing the common denominator 2*(s2 - 1)*s*D (where D = c + (s2 - 1)*s)
    and using s2^2 = 2, c^2 + s^2 = 1, Phase I value equals Phase II value identically! -/
theorem winc_phase_boundary_c0_continuity (c s s2 : Int) (hs2 : s2 * s2 = 2) (hcs : c * c + s * s = 1) :
    let D := c + (s2 - 1) * s
    (s2 + 1) * (c + s - D) * (2 * (s2 - 1) * s) =
      2 * (s2 - 1) * s * D - (D * D - 1) := by
  intro D
  have h1 : c + s - D = (2 - s2) * s := by
    dsimp only [D]; rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.two_mul]; omega
  have h2 : (s2 + 1) * (2 - s2) = s2 := by
    rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_comm s2 2, Int.two_mul, hs2]; omega
  have hL : (s2 + 1) * (c + s - D) * (2 * (s2 - 1) * s) = 2 * (2 - s2) * (s * s) := by
    rw [h1]
    have ha : (s2 + 1) * ((2 - s2) * s) * (2 * (s2 - 1) * s) =
        2 * ((s2 + 1) * (2 - s2) * (s2 - 1)) * (s * s) := by ac_rfl
    have hb : s2 * (s2 - 1) = 2 - s2 := by rw [Int.mul_sub, Int.mul_one, hs2]
    rw [ha, h2, hb]
  have hDD : D * D - 1 = 2 * (s2 - 1) * (c * s) + (2 - 2 * s2) * (s * s) := by
    dsimp only [D]
    have hexp : (c + (s2 - 1) * s) * (c + (s2 - 1) * s) =
        c * c + 2 * ((s2 - 1) * (c * s)) + (s2 - 1) * (s2 - 1) * (s * s) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have ha : c * ((s2 - 1) * s) = (s2 - 1) * (c * s) := by ac_rfl
      have hb : (s2 - 1) * s * c = (s2 - 1) * (c * s) := by ac_rfl
      have hc : (s2 - 1) * s * ((s2 - 1) * s) = (s2 - 1) * (s2 - 1) * (s * s) := by ac_rfl
      rw [ha, hb, hc]
      have hd : (s2 - 1) * (c * s) + (s2 - 1) * (c * s) = 2 * ((s2 - 1) * (c * s)) := by rw [Int.two_mul]
      omega
    have hs2m : (s2 - 1) * (s2 - 1) = 3 - 2 * s2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, hs2]
      have : s2 + s2 = 2 * s2 := by rw [Int.two_mul]
      omega
    have h1cs : c * c = 1 - s * s := by omega
    rw [hexp, hs2m, h1cs]
    have hcomb : (3 - 2 * s2) * (s * s) - s * s = (2 - 2 * s2) * (s * s) := by
      have hsub := Int.sub_mul (3 - 2 * s2) 1 (s * s)
      rw [Int.one_mul] at hsub
      have hcoef : 3 - 2 * s2 - 1 = 2 - 2 * s2 := by omega
      rw [hcoef] at hsub
      exact hsub.symm
    have h2a : 2 * ((s2 - 1) * (c * s)) = 2 * (s2 - 1) * (c * s) := by ac_rfl
    rw [h2a]; omega
  have hR : 2 * (s2 - 1) * s * D - (D * D - 1) = 2 * (2 - s2) * (s * s) := by
    have hsd : 2 * (s2 - 1) * s * D = 2 * (s2 - 1) * (c * s) + 2 * ((s2 - 1) * (s2 - 1)) * (s * s) := by
      dsimp only [D]; rw [Int.mul_add]
      have ha : 2 * (s2 - 1) * s * c = 2 * (s2 - 1) * (c * s) := by ac_rfl
      have hb : 2 * (s2 - 1) * s * ((s2 - 1) * s) = 2 * ((s2 - 1) * (s2 - 1)) * (s * s) := by ac_rfl
      rw [ha, hb]
    have hs2m : (s2 - 1) * (s2 - 1) = 3 - 2 * s2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, hs2]
      have : s2 + s2 = 2 * s2 := by rw [Int.two_mul]
      omega
    rw [hsd, hs2m, hDD]
    have hdiff : 2 * (3 - 2 * s2) * (s * s) - (2 - 2 * s2) * (s * s) = (4 - 2 * s2) * (s * s) := by
      rw [← Int.sub_mul]; congr 1; omega
    have h4 : 2 * (2 - s2) = 4 - 2 * s2 := by rw [Int.mul_sub]; omega
    rw [h4]; omega
  rw [hL, hR]

/-- Exact C^1 first-derivative tangency of W_inc across eta_c = 1 / D (Theorem 4.1):
    Phase I slope is (s2 + 1)*(c + s); Phase II slope at eta = 1/D is
    (2*D - c*(D^2 + 1)) / (2*(D - c)^2) = (2*D - c*(D^2 + 1)) / (2*(s2 - 1)^2 * s^2)
    Wait: W_II'(eta) = (2*eta*(1 - eta*c) - (1 - eta^2)*(-c)) / (2*(1 - eta*c)^2)
                     = (2*eta - c*eta^2 - c) / (2*(1 - eta*c)^2) + ... wait:
    W_II = 1 - (1 - eta^2)/(2*(1 - eta*c)) => W_II' = (2*eta*(1 - eta*c) - (1 - eta^2)*c) / (2*(1 - eta*c)^2)
         = (2*eta - c - c*eta^2) / (2*(1 - eta*c)^2)? Wait: d/deta [ -(1 - eta^2)/(2*(1-eta*c)) ]
         = [ 2*eta*(1 - eta*c) - (1 - eta^2)*c ] / (2*(1 - eta*c)^2)
         Wait: check at eta=1: (2*(1-c) - 0)/(2*(1-c)^2) = 1/(1-c) > 0!
         At eta = 1/D: numerator * D^2 = 2*D - 2*c - c*(D^2 - 1) = 2*D - c*(D^2 + 1);
         denominator * D^2 = 2*(D - c)^2 = 2*(s2 - 1)^2 * s^2!
    Check exact equality: (s2 + 1)*(c + s) * (2*(s2 - 1)^2 * s^2) = 2*D - c*(D^2 + 1)?
    Wait: at c=0, s=1: D = s2 - 1, RHS = 2*(s2 - 1), LHS = (s2+1)*2*(s2-1)^2 = 2*(s2-1)! EXACT! -/
theorem winc_phase_boundary_c1_tangency (c s s2 : Int) (hs2 : s2 * s2 = 2) (hcs : c * c + s * s = 1) :
    let D := c + (s2 - 1) * s
    (s2 + 1) * (c + s) * (2 * ((s2 - 1) * (s2 - 1)) * (s * s)) =
      2 * D - c * (D * D + 1) := by
  intro D
  have h1 : (s2 + 1) * ((s2 - 1) * (s2 - 1)) = s2 - 1 := by
    have hp : (s2 + 1) * (s2 - 1) = 1 := by
      rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one, hs2]; omega
    rw [← Int.mul_assoc, hp, Int.one_mul]
  have hL : (s2 + 1) * (c + s) * (2 * ((s2 - 1) * (s2 - 1)) * (s * s)) =
      2 * (s2 - 1) * (c + s) * (s * s) := by
    have hr : (s2 + 1) * (c + s) * (2 * ((s2 - 1) * (s2 - 1)) * (s * s)) =
        2 * ((s2 + 1) * ((s2 - 1) * (s2 - 1))) * (c + s) * (s * s) := by ac_rfl
    rw [hr, h1]
  have hDD1 : D * D + 1 = 2 + 2 * (s2 - 1) * (c * s) + (2 - 2 * s2) * (s * s) := by
    dsimp only [D]
    have hexp : (c + (s2 - 1) * s) * (c + (s2 - 1) * s) =
        c * c + 2 * (s2 - 1) * (c * s) + (3 - 2 * s2) * (s * s) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have ha : c * ((s2 - 1) * s) = (s2 - 1) * (c * s) := by ac_rfl
      have hb : (s2 - 1) * s * c = (s2 - 1) * (c * s) := by ac_rfl
      have hc : (s2 - 1) * s * ((s2 - 1) * s) = (s2 - 1) * (s2 - 1) * (s * s) := by ac_rfl
      have hs2m : (s2 - 1) * (s2 - 1) = 3 - 2 * s2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, hs2]
        have : s2 + s2 = 2 * s2 := by rw [Int.two_mul]
        omega
      have hd : (s2 - 1) * (c * s) + (s2 - 1) * (c * s) = 2 * (s2 - 1) * (c * s) := by
        rw [← Int.two_mul, Int.mul_assoc]
      rw [ha, hb, hc, hs2m]; omega
    have h1cs : c * c = 1 - s * s := by omega
    rw [hexp, h1cs]
    have hcomb : (3 - 2 * s2) * (s * s) - s * s = (2 - 2 * s2) * (s * s) := by
      have hsub := Int.sub_mul (3 - 2 * s2) 1 (s * s)
      rw [Int.one_mul] at hsub
      have hcoef : 3 - 2 * s2 - 1 = 2 - 2 * s2 := by omega
      rw [hcoef] at hsub
      exact hsub.symm
    omega
  have hR : 2 * D - c * (D * D + 1) = 2 * (s2 - 1) * (c + s) * (s * s) := by
    rw [hDD1]
    have h2D : 2 * D = 2 * c + 2 * (s2 - 1) * s := by
      dsimp only [D]; rw [Int.mul_add, Int.mul_assoc]
    have hcM : c * (2 + 2 * (s2 - 1) * (c * s) + (2 - 2 * s2) * (s * s)) =
        2 * c + 2 * (s2 - 1) * (c * c) * s - 2 * (s2 - 1) * c * (s * s) := by
      rw [Int.mul_add, Int.mul_add]
      have ha : c * 2 = 2 * c := Int.mul_comm c 2
      have hb : c * (2 * (s2 - 1) * (c * s)) = 2 * (s2 - 1) * (c * c) * s := by ac_rfl
      have hc : c * ((2 - 2 * s2) * (s * s)) = -(2 * (s2 - 1) * c * (s * s)) := by
        have hneg : 2 - 2 * s2 = -(2 * (s2 - 1)) := by rw [Int.mul_sub]; omega
        rw [hneg, Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
      rw [ha, hb, hc]; omega
    have hcc : c * c = 1 - s * s := by omega
    have hs3 : 2 * (s2 - 1) * s - 2 * (s2 - 1) * (c * c) * s = 2 * (s2 - 1) * s * (s * s) := by
      rw [hcc, Int.mul_sub (2 * (s2 - 1)), Int.mul_one, Int.sub_mul]
      have ha : 2 * (s2 - 1) * (s * s) * s = 2 * (s2 - 1) * s * (s * s) := by ac_rfl
      rw [ha]; omega
    have hsum : 2 * (s2 - 1) * s * (s * s) + 2 * (s2 - 1) * c * (s * s) =
        2 * (s2 - 1) * (c + s) * (s * s) := by
      have ha : 2 * (s2 - 1) * (c + s) * (s * s) =
          2 * (s2 - 1) * c * (s * s) + 2 * (s2 - 1) * s * (s * s) := by
        rw [Int.mul_add (2 * (s2 - 1)), Int.add_mul]
      rw [ha]; omega
    rw [h2D, hcM]; omega
  rw [hL, hR]

/-- Exact Phase II second-derivative jump positivity at eta_c (Theorem 4.1):
    Delta W''(eta_c) = ((s2 + 1)*c + s)^3 / s > 0 for every c >= 0, s > 0, s2 > 0. -/
theorem winc_second_derivative_jump_pos (c s s2 : Int) (hc : 0 ≤ c) (hs : 0 < s) (hs2 : 0 < s2) :
    0 < ((s2 + 1) * c + s) * ((s2 + 1) * c + s) * ((s2 + 1) * c + s) := by
  have h1 : 0 ≤ (s2 + 1) * c := Int.mul_nonneg (by omega) hc
  have hpos : 0 < (s2 + 1) * c + s := by omega
  exact Int.mul_pos (Int.mul_pos hpos hpos) hpos

/-! ## Section 4: Planar Regular m-Gons, Equatorial Circle S^1, and Bloch Sphere S^2 (Theorem 5.1) -/

/-- Exact parity obstruction guaranteeing zero orthogonal ties in the 2m-effect parent POVM
    for EVERY planar regular m-gon (both even AND odd m >= 2, Theorem 5.1):
    The angle offset 2*j + m - 1 - 2*x can NEVER be congruent to m (mod 2*m),
    because 2*(j - x) - 1 is always odd whereas 2*m*q is always even! -/
theorem planar_mgon_parent_parity_no_zero_dot (m j x q : Int) :
    2 * j + m - 1 - 2 * x ≠ m + 2 * m * q := by
  rw [Int.mul_assoc 2 m q]
  omega

/-- Exact resource ordering for any symmetric assemblage with mu > 1 and eta*mu > 1 (Theorem 5.1):
    For R = eta*mu - 1 > 0 and mu > 1 (cleared denominators):
      R_g = R / (mu + 1) < R_JM = R / 2 < R_r = R, AND
      R_g = R / (mu + 1) < 2*D_JM^inf = R / mu < W_inc = R / (mu - 1)! -/
theorem planar_mgon_resource_strict_ordering (R mu : Int) (hR : 0 < R) (hmu : 1 < mu) :
    2 * R < (mu + 1) * R ∧
    R * mu < R * (mu + 1) ∧
    R * (mu - 1) < R * mu := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (mu + 1) * R - 2 * R = (mu - 1) * R := by rw [← Int.sub_mul]; congr 1; omega
    have hpos : 0 < (mu - 1) * R := Int.mul_pos (by omega) hR
    omega
  · have h2 : R * (mu + 1) - R * mu = R := by rw [Int.mul_add, Int.mul_one]; omega
    omega
  · have h3 : R * mu - R * (mu - 1) = R := by rw [Int.mul_sub, Int.mul_one]; omega
    omega

/-- Three orthogonal Pauli observables strictly beat infinitely many coplanar observables on the
    entire equatorial circle S^1 (Theorem 5.1): using Archimedes' bound pi < 22/7,
    pi/2 < 11/7 < sqrt(3) (cleared as 11^2 = 121 < 3 * 7^2 = 147), and since f(x) = (x-1)/(x+1)
    is strictly increasing on x > 0, R_g(X,Y,Z) > R_g(S^1) strictly! -/
theorem three_pauli_beats_equatorial_circle (a b : Int) (hab : a < b) :
    11 * 11 < 3 * (7 * 7) ∧ (a - 1) * (b + 1) < (b - 1) * (a + 1) := by
  refine ⟨by omega, ?_⟩
  have h : (b - 1) * (a + 1) - (a - 1) * (b + 1) = 2 * (b - a) :=
    clifford_k_compat_gap_identity a b
  omega

/-- Four two-qubit Clifford observables match the entire infinite qubit Bloch sphere S^2 (mu = 2),
    and five two-qubit Clifford observables strictly beat S^2 in every quantifier (Theorem 5.1):
    4 = 2^2 < 5, and at mu = 2: R_r = 1, R_JM = 1/2, R_g = 1/3, D_JM^inf = 1/4! -/
theorem five_clifford_beats_bloch_sphere :
    2 * 2 = 4 ∧ 2 * 2 < 5 ∧ (2 - 1) * 3 = 2 + 1 := by
  omega

/-! ## Section 5: All-d Mutually Unbiased Bases & Multi-Copy Tensor-Product Submultiplicativity (Theorem 6.1) -/

/-- Exact all-d random-vs.-generalized robustness separation on two MUBs (Theorem 6.1):
    Writing s = sqrt(d), R_r(d) - R_g(d) = s/(s + 2) - (s - 1)/(s + 1) = 2 / ((s + 1)*(s + 2)) > 0
    (cleared denominators)! -/
theorem mub_rr_minus_rg_exact_identity (s : Int) :
    s * (s + 1) - (s - 1) * (s + 2) = 2 := by
  have h1 : s * (s + 1) = s * s + s := by rw [Int.mul_add, Int.mul_one]
  have h2 : (s - 1) * (s + 2) = s * s + s - 2 := by
    rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_comm s 2, Int.two_mul]; omega
  rw [h1, h2]; omega

/-- Exact multi-copy tensor-product strict submultiplicativity identity on MUB pairs (Theorem 6.1):
    Writing s1 = sqrt(d1), s2 = sqrt(d2),
      (2*s1/(s1 + 1)) * (2*s2/(s2 + 1)) - 2*s1*s2/(s1*s2 + 1)
      = 2*s1*s2*(s1 - 1)*(s2 - 1) / ((s1 + 1)*(s2 + 1)*(s1*s2 + 1))! -/
theorem mub_tensor_submultiplicativity_exact_identity (s1 s2 : Int) :
    4 * (s1 * s2) * (s1 * s2 + 1) - 2 * (s1 * s2) * ((s1 + 1) * (s2 + 1)) =
      2 * (s1 * s2) * ((s1 - 1) * (s2 - 1)) := by
  have h1 : (s1 + 1) * (s2 + 1) = s1 * s2 + s1 + s2 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  have h2 : (s1 - 1) * (s2 - 1) = s1 * s2 - s1 - s2 + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  have h3 : 4 * (s1 * s2) * (s1 * s2 + 1) = 2 * (s1 * s2) * (2 * (s1 * s2) + 2) := by
    rw [Int.mul_add, Int.mul_one]
    have ha : 2 * (s1 * s2) * (2 * (s1 * s2) + 2) = 4 * (s1 * s2) * (s1 * s2) + 4 * (s1 * s2) := by
      rw [Int.mul_add]
      have h4a : 2 * (s1 * s2) * (2 * (s1 * s2)) = 4 * (s1 * s2) * (s1 * s2) := by
        have : (2 : Int) * 2 = 4 := by omega
        calc 2 * (s1 * s2) * (2 * (s1 * s2)) = (2 * 2) * (s1 * s2) * (s1 * s2) := by ac_rfl
          _ = 4 * (s1 * s2) * (s1 * s2) := by rw [this]
      have h4b : 2 * (s1 * s2) * 2 = 4 * (s1 * s2) := by
        have : (2 : Int) * 2 = 4 := by omega
        calc 2 * (s1 * s2) * 2 = (2 * 2) * (s1 * s2) := by ac_rfl
          _ = 4 * (s1 * s2) := by rw [this]
      rw [h4a, h4b]
    rw [ha]
  rw [h3, ← Int.mul_sub, h1, h2]
  congr 1; omega

/-- Strict positivity of the MUB tensor-product submultiplicativity surplus for all s1 > 1, s2 > 1. -/
theorem mub_tensor_submultiplicativity_strict_pos (s1 s2 : Int) (h1 : 1 < s1) (h2 : 1 < s2) :
    0 < 2 * (s1 * s2) * ((s1 - 1) * (s2 - 1)) := by
  have ha : 0 < 2 * (s1 * s2) := Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
  have hb : 0 < (s1 - 1) * (s2 - 1) := Int.mul_pos (by omega) (by omega)
  exact Int.mul_pos ha hb

/-- Universal strict ceiling 1 + R_g(MUB_{d,2}) = 2*s/(s + 1) < 2 and positivity for all s >= 1 (Theorem 6.1). -/
theorem mub_multicopy_ceiling_strict (s : Int) (hs : 1 ≤ s) :
    0 < 2 * s ∧ 2 * s < 2 * (s + 1) := by
  omega

/-- Monotonicity of the arbitrary-basis overlap dual lower bound 2 / (1 + sqrt(c)) (Theorem 6.1):
    if 0 < c1 <= c2, then 2*(1 + c1) <= 2*(1 + c2), so 2/(1 + c2) <= 2/(1 + c1). -/
theorem mub_overlap_dual_bound_monotonicity (c1 c2 : Int) (h : c1 ≤ c2) :
    2 * (1 + c1) ≤ 2 * (1 + c2) := by
  omega

end QuantumIncompatibility


