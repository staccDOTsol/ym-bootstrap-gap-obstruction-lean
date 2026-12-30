/-!
# Algebraic Bounds, Exact Reductions, and Obstructions in December 2026
# Yang-Mills Mass-Gap Approaches

Standalone zero-import Lean 4.37.1 formalization companion to a technical audit
of five December 2026 arXiv preprints on the Yang-Mills mass-gap problem:

1. Xizhe Liu, *Bootstrapping Lattice Yang-Mills Theory in Hamiltonian
   Formalism*, arXiv:2612.42170v1 (29 Dec 2026).
2. Arshid Shabir, *Spectral Convergence and Continuum Gap Persistence in
   Yang-Mills Theory*, arXiv:2612.30552v1 (Dec 2026).
3. Tatsuhiro Misumi, *Glueball bound state and mass gap at weak coupling in
   SU(2) lattice gauge theory on R^2 x T^2 with 't Hooft flux*,
   arXiv:2612.00849v1 (2 Dec 2026).
4. Hao Shen, *Anisotropic lattice Yang-Mills: mass gap at semi-strong
   couplings*, arXiv:2611.39042v1 (1 Dec 2026).
5. Tsuneo Suzuki, *The Yang-Mills Mass Gap and Violation of Non-Abelian
   Bianchi Identity*, arXiv:2612.28122v2 (review note; phenomenological /
   lattice-MC summary, no rigorous gap proof claimed).

Honest scope: this file does NOT claim to solve the Clay Millennium Yang-Mills
Existence and Mass Gap problem. Every theorem is an unconditional algebraic,
spectral-moment, matrix, or combinatorial statement over `Nat`, `Int`, `Rat`,
or an explicit noncommutative ring structure parameter (not a Lean `axiom`).

Author: Jarett Dunn (@staccoverflow)
License: MIT
-/

namespace YMBootstrapGapObstruction

/-! ## Shared Rational Helpers -/

private theorem rat_zero_sub (a : Rat) : (0 : Rat) - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) ?_
  intro heq
  subst heq
  exact Rat.not_lt.mpr h1 h2

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) ?_
  intro heq
  subst heq
  exact Rat.not_lt.mpr h2 h1

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

private theorem rat_eq_or_lt_of_le {a b : Rat} (h : a ≤ b) : a = b ∨ a < b := by
  rcases Rat.le_iff_lt_or_eq.mp h with hlt | heq
  · exact Or.inr hlt
  · exact Or.inl heq

private theorem rat_nat_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  change Rat.blt 0 (n : Rat) = true
  unfold Rat.blt
  simp [h]

private theorem rat_nat_ne_zero {n : Nat} (h : n ≠ 0) : (n : Rat) ≠ 0 := by
  intro hz
  have h1 : ((n : Int) : Rat) = ((0 : Int) : Rat) := hz
  have h2 : (n : Int) = 0 := Rat.intCast_inj.mp h1
  omega

private theorem rat_int_ne_zero {a : Int} (h : a ≠ 0) : (a : Rat) ≠ 0 := by
  intro hz
  exact h (Rat.intCast_inj.mp hz)

private theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by
  rw [← Rat.intCast_ofNat (a := 1), ← Rat.intCast_ofNat (a := 2), ← Rat.intCast_add]; rfl
private theorem rat_two_add_two : (2 : Rat) + 2 = 4 := by
  rw [← Rat.intCast_ofNat (a := 2), ← Rat.intCast_ofNat (a := 4), ← Rat.intCast_add]; rfl
private theorem rat_four_add_four : (4 : Rat) + 4 = 8 := by
  rw [← Rat.intCast_ofNat (a := 4), ← Rat.intCast_ofNat (a := 8), ← Rat.intCast_add]; rfl
private theorem rat_18_add_18 : (18 : Rat) + 18 = 36 := by
  rw [← Rat.intCast_ofNat (a := 18), ← Rat.intCast_ofNat (a := 36), ← Rat.intCast_add]; rfl
private theorem rat_4_add_77 : (4 : Rat) + 77 = 81 := by
  rw [← Rat.intCast_ofNat (a := 4), ← Rat.intCast_ofNat (a := 77), ← Rat.intCast_add]; rfl
private theorem rat_16_add_4 : (16 : Rat) + 4 = 20 := by
  rw [← Rat.intCast_ofNat (a := 16), ← Rat.intCast_ofNat (a := 4), ← Rat.intCast_ofNat (a := 20), ← Rat.intCast_add]; rfl
private theorem rat_two_mul_two : (2 : Rat) * 2 = 4 := by
  rw [← Rat.intCast_ofNat (a := 2), ← Rat.intCast_ofNat (a := 4), ← Rat.intCast_mul]; rfl
private theorem rat_five_mul_five : (5 : Rat) * 5 = 25 := by
  rw [← Rat.intCast_ofNat (a := 5), ← Rat.intCast_ofNat (a := 25), ← Rat.intCast_mul]; rfl
private theorem rat_nine_mul_two : (9 : Rat) * 2 = 18 := by
  rw [← Rat.intCast_ofNat (a := 9), ← Rat.intCast_ofNat (a := 2), ← Rat.intCast_ofNat (a := 18), ← Rat.intCast_mul]; rfl
private theorem rat_nine_mul_nine : (9 : Rat) * 9 = 81 := by
  rw [← Rat.intCast_ofNat (a := 9), ← Rat.intCast_ofNat (a := 81), ← Rat.intCast_mul]; rfl
private theorem rat_nine_mul_neg4 : (9 : Rat) * (2 * (-2)) = -36 := by
  rw [← Rat.intCast_ofNat (a := 9), ← Rat.intCast_ofNat (a := 2), ← Rat.intCast_ofNat (a := 36),
      ← Rat.intCast_neg, ← Rat.intCast_mul, ← Rat.intCast_mul]; rfl

private theorem rat_one_pos : (0 : Rat) < 1 := by change Rat.blt 0 1 = true; unfold Rat.blt; decide
private theorem rat_two_pos : (0 : Rat) < 2 := by change Rat.blt 0 2 = true; unfold Rat.blt; decide
private theorem rat_three_pos : (0 : Rat) < 3 := by change Rat.blt 0 3 = true; unfold Rat.blt; decide
private theorem rat_four_pos : (0 : Rat) < 4 := by change Rat.blt 0 4 = true; unfold Rat.blt; decide
private theorem rat_five_pos : (0 : Rat) < 5 := by change Rat.blt 0 5 = true; unfold Rat.blt; decide
private theorem rat_nine_pos : (0 : Rat) < 9 := by change Rat.blt 0 9 = true; unfold Rat.blt; decide
private theorem rat_64_pos : (0 : Rat) < 64 := by change Rat.blt 0 64 = true; unfold Rat.blt; decide
private theorem rat_77_pos : (0 : Rat) < 77 := by change Rat.blt 0 77 = true; unfold Rat.blt; decide
private theorem rat_20_lt_25 : (20 : Rat) < 25 := by change Rat.blt 20 25 = true; unfold Rat.blt; decide

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := by
  intro h; have hp := rat_two_pos; rw [h] at hp; exact Rat.lt_irrefl hp
private theorem rat_three_ne_zero : (3 : Rat) ≠ 0 := by
  intro h; have hp := rat_three_pos; rw [h] at hp; exact Rat.lt_irrefl hp
private theorem rat_four_ne_zero : (4 : Rat) ≠ 0 := by
  intro h; have hp := rat_four_pos; rw [h] at hp; exact Rat.lt_irrefl hp
private theorem rat_nine_ne_zero : (9 : Rat) ≠ 0 := by
  intro h; have hp := rat_nine_pos; rw [h] at hp; exact Rat.lt_irrefl hp

private theorem rat_mul_div_cancel (a b : Rat) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.div_def, rat_mul_left_comm, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem rat_div_mul_cancel (a b : Rat) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.mul_comm, rat_mul_div_cancel a b hb]

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  cases Rat.le_total (a := 0) (b := x) with
  | inl hx => exact Rat.mul_nonneg hx hx
  | inr hx =>
    have hnx : 0 ≤ -x := by
      have h := Rat.add_le_add_right (c := -x).mpr hx
      rw [Rat.add_neg_cancel, Rat.zero_add] at h
      exact h
    have hsq : (-x) * (-x) = x * x := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← hsq]
    exact Rat.mul_nonneg hnx hnx

private theorem rat_sq_pos_of_ne_zero {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  have hnn : 0 ≤ x * x := rat_sq_nonneg x
  have hne : x * x ≠ 0 := by
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with h | h <;> exact hx h
  exact Rat.lt_of_le_of_ne hnn (Ne.symm hne)

private theorem rat_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have h' := Rat.add_le_add_right (c := a).mpr h
  rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h'
  exact h'

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h' := Rat.add_le_add_right (c := -a).mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h'
  exact h'

private theorem rat_lt_of_sub_pos {a b : Rat} (h : 0 < b - a) : a < b := by
  have h' := Rat.add_lt_add_right (c := a).mpr h
  rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h'
  exact h'

private theorem rat_sub_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a := by
  have h' := Rat.add_lt_add_right (c := -a).mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h'
  exact h'

private theorem rat_mul_neg_of_pos_neg {a b : Rat} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hnb : 0 < -b := by
    have h := rat_sub_pos_of_lt hb
    rwa [rat_zero_sub] at h
  have hpos : 0 < a * (-b) := Rat.mul_pos ha hnb
  rw [Rat.mul_neg] at hpos
  exact rat_lt_of_sub_pos (a := a * b) (b := 0) (by rwa [rat_zero_sub])

private theorem rat_nonneg_of_mul_nonneg_pos {a b : Rat} (ha : 0 < a) (hab : 0 ≤ a * b) :
    0 ≤ b := by
  cases Rat.le_total (a := 0) (b := b) with
  | inl hb => exact hb
  | inr hb =>
    cases rat_eq_or_lt_of_le hb with
    | inl h0 => rw [h0]; exact Rat.le_refl
    | inr hlt => exact False.elim (Rat.not_lt.mpr hab (rat_mul_neg_of_pos_neg ha hlt))

private theorem rat_pos_of_mul_pos_pos {a b : Rat} (ha : 0 < a) (hab : 0 < a * b) :
    0 < b := by
  cases Rat.le_total (a := b) (b := 0) with
  | inr hb =>
    exact Rat.lt_of_le_of_ne hb (by
      intro h0; rw [← h0, Rat.mul_zero] at hab; exact Rat.lt_irrefl hab)
  | inl hb =>
    cases rat_eq_or_lt_of_le hb with
    | inl h0 => rw [h0, Rat.mul_zero] at hab; exact False.elim (Rat.lt_irrefl hab)
    | inr hlt => exact False.elim (Rat.lt_irrefl (rat_lt_trans hab (rat_mul_neg_of_pos_neg ha hlt)))

private theorem rat_add_pos_of_nonneg_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : (0 : Rat) + 0 < 0 + b := Rat.add_lt_add_left.mpr hb
  have h2 : (0 : Rat) + b ≤ a + b := Rat.add_le_add_right.mpr ha
  rw [Rat.zero_add] at h1
  exact rat_lt_of_lt_of_le h1 h2

private theorem rat_add_pos_of_pos_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [Rat.add_comm]
  exact rat_add_pos_of_nonneg_pos hb ha

private theorem rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ := by
  have hane : a ≠ 0 := by intro h; rw [h] at ha; exact Rat.lt_irrefl ha
  have hprod : 0 < a * a⁻¹ := by rw [Rat.mul_inv_cancel a hane]; exact rat_one_pos
  exact rat_pos_of_mul_pos_pos ha hprod

private theorem rat_quad_complete_square (delta target : Rat) :
    4 * (delta * (delta - target)) =
      (2 * delta - target) * (2 * delta - target) - target * target := by
  have h1 : (2 * delta - target) * (2 * delta - target) =
      4 * delta * delta - 4 * delta * target + target * target := by
    rw [rat_sub_mul, rat_mul_sub, rat_mul_sub]
    have ha : (2 * delta) * (2 * delta) = 4 * delta * delta := by
      calc (2 * delta) * (2 * delta)
          = (2 * 2) * (delta * delta) := by
              rw [Rat.mul_assoc, rat_mul_left_comm delta 2 delta, ← Rat.mul_assoc]
        _ = 4 * delta * delta := by rw [rat_two_mul_two, Rat.mul_assoc]
    have hb : (2 * delta) * target + target * (2 * delta) = 4 * delta * target := by
      rw [Rat.mul_comm target (2 * delta)]
      calc (2 * delta) * target + (2 * delta) * target
          = (2 + 2) * (delta * target) := by rw [Rat.add_mul, Rat.mul_assoc]
        _ = 4 * delta * target := by rw [rat_two_add_two, Rat.mul_assoc]
    rw [ha]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    calc 4 * delta * delta + -(2 * delta * target) + (-(target * (2 * delta)) + target * target)
        = 4 * delta * delta + (-(2 * delta * target) + -(target * (2 * delta))) + target * target := by
            simp only [Rat.add_assoc]
      _ = 4 * delta * delta + -(2 * delta * target + target * (2 * delta)) + target * target := by
            rw [Rat.neg_add]
      _ = 4 * delta * delta + -(4 * delta * target) + target * target := by rw [hb]
  rw [h1, Rat.add_sub_cancel, rat_mul_sub, rat_mul_sub, ← Rat.mul_assoc, ← Rat.mul_assoc]

private theorem rat_delta_gap_lower_bound (delta target : Rat) :
    -(target * target) ≤ 4 * (delta * (delta - target)) := by
  rw [rat_quad_complete_square]
  have h := Rat.add_le_add_right (c := -(target * target)).mpr (rat_sq_nonneg (2 * delta - target))
  rw [Rat.zero_add, ← Rat.sub_eq_add_neg] at h
  exact h

/-! ## Section 1: Hamiltonian Bootstrap Linear Gap Duality & Blindness (arXiv:2612.42170) -/

/-- Quadratic form of the linear mass-gap moment matrix `M~^Delta` evaluated on
a finite spectral decomposition `spec : List (energy, weight)` (Liu eq. 3058). -/
def linGapQuad (target : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (e, w) :: rest => e * (e - target) * w + linGapQuad target rest

/-- Theorem 1.1 (Soundness of `M~^Delta >= 0`, Liu eq. 3058-3068):
If every excited mode with positive weight satisfies `E = 0` or `E >= target`,
and all energies and weights are nonnegative, then `linGapQuad target spec >= 0`.
Hence infeasibility of `M~^Delta >= 0` rigorously upper-bounds the true mass gap. -/
theorem linGapQuad_nonneg_of_gap (target : Rat) (spec : List (Rat × Rat))
    (hspec : ∀ p ∈ spec, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 = 0 ∨ target ≤ p.1)) :
    0 ≤ linGapQuad target spec := by
  induction spec with
  | nil => exact Rat.le_refl
  | cons p rest ih =>
    simp only [linGapQuad]
    have hp := hspec p (List.Mem.head rest)
    have hrest : 0 ≤ linGapQuad target rest :=
      ih (fun q hq => hspec q (List.Mem.tail p hq))
    have hterm : 0 ≤ p.1 * (p.1 - target) * p.2 := by
      cases hp.2.2 with
      | inl hz =>
        rw [hz, Rat.zero_mul, Rat.zero_mul]
        exact Rat.le_refl
      | inr hge =>
        exact Rat.mul_nonneg (Rat.mul_nonneg hp.1 (rat_sub_nonneg_of_le hge)) hp.2.1
    exact Rat.add_nonneg hterm hrest

/-- Theorem 1.2 (Upper-bound witness from `M~^Delta` failure):
If a physical spectrum (`E >= 0, w >= 0`) produces a strictly negative quadratic
value at `target`, then there exists an active excited mode strictly inside `(0, target)`. -/
theorem linGap_upper_bound_witness (target : Rat) (spec : List (Rat × Rat))
    (hnn : ∀ p ∈ spec, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hneg : linGapQuad target spec < 0) :
    ∃ p ∈ spec, 0 < p.2 ∧ 0 < p.1 ∧ p.1 < target := by
  induction spec with
  | nil =>
    simp only [linGapQuad] at hneg
    exact False.elim (Rat.lt_irrefl hneg)
  | cons p rest ih =>
    simp only [linGapQuad] at hneg
    have hp := hnn p (List.Mem.head rest)
    by_cases hterm : p.1 * (p.1 - target) * p.2 < 0
    · have hw_ne : p.2 ≠ 0 := by
        intro hw; rw [hw, Rat.mul_zero] at hterm; exact Rat.lt_irrefl hterm
      have he_ne : p.1 ≠ 0 := by
        intro he; rw [he, Rat.zero_mul, Rat.zero_mul] at hterm; exact Rat.lt_irrefl hterm
      have hw_pos : 0 < p.2 := Rat.lt_of_le_of_ne hp.2 (Ne.symm hw_ne)
      have he_pos : 0 < p.1 := Rat.lt_of_le_of_ne hp.1 (Ne.symm he_ne)
      have hlt_target : p.1 < target := by
        cases Rat.le_total (a := target) (b := p.1) with
        | inr hle =>
          exact Rat.lt_of_le_of_ne hle (by
            intro heq
            rw [heq, Rat.sub_self, Rat.mul_zero, Rat.zero_mul] at hterm
            exact Rat.lt_irrefl hterm)
        | inl hge =>
          have hge0 := Rat.mul_nonneg (Rat.mul_nonneg hp.1 (rat_sub_nonneg_of_le hge)) hp.2
          exact False.elim (Rat.not_lt.mpr hge0 hterm)
      exact ⟨p, List.Mem.head rest, hw_pos, he_pos, hlt_target⟩
    · have hterm_nn : 0 ≤ p.1 * (p.1 - target) * p.2 := Rat.not_lt.mp hterm
      have hrest_neg : linGapQuad target rest < 0 := by
        cases Rat.le_total (a := 0) (b := linGapQuad target rest) with
        | inl hrnn =>
          exact False.elim (Rat.not_lt.mpr (Rat.add_nonneg hterm_nn hrnn) hneg)
        | inr hrle =>
          exact Rat.lt_of_le_of_ne hrle (by
            intro hz
            rw [hz, Rat.add_zero] at hneg
            exact hterm hneg)
      obtain ⟨q, hq_mem, hq⟩ := ih (fun r hr => hnn r (List.Mem.tail p hr)) hrest_neg
      exact ⟨q, List.Mem.tail p hq_mem, hq⟩

/-- Quadratic form of a symmetric 2x2 rational matrix `[[a, b], [b, d]]`. -/
def sym2Quad (a b d x y : Rat) : Rat :=
  a * x * x + 2 * b * x * y + d * y * y

/-- Theorem 1.3 (`M~^Delta > 0` does NOT imply `M^G >= 0`, confirming Liu L3105):
With `S = [[10, 0], [0, 10]]`, `M^G = [[1, 2], [2, 1]]` (strictly positive diagonal),
and `target = 1`, the linear gap matrix `M~^Delta = S - target * M^G` is strictly
positive definite on all `(x, y) ≠ (0, 0)`, yet `M^G` is strictly negative at `(1, -1)`. -/
theorem mDelta_pd_does_not_imply_mG_psd :
    (∀ x y : Rat, (x ≠ 0 ∨ y ≠ 0) → 0 < sym2Quad 9 (-2) 9 x y) ∧
    sym2Quad 1 2 1 1 (-1) < 0 := by
  constructor
  · intro x y hnz
    have hdecomp : 9 * sym2Quad 9 (-2) 9 x y =
        (9 * x - 2 * y) * (9 * x - 2 * y) + 77 * (y * y) := by
      simp only [sym2Quad]
      have h9x : 9 * (9 * x * x + 2 * (-2) * x * y + 9 * y * y) =
          81 * x * x - 36 * x * y + 81 * y * y := by
        rw [Rat.mul_add, Rat.mul_add]
        have h1 : 9 * (9 * x * x) = 81 * x * x := by
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, rat_nine_mul_nine]
        have h2 : 9 * (2 * (-2) * x * y) = -(36 * x * y) := by
          calc 9 * (2 * (-2) * x * y)
              = (9 * (2 * (-2))) * x * y := by rw [← Rat.mul_assoc 9, ← Rat.mul_assoc 9]
            _ = (-36) * x * y := by rw [rat_nine_mul_neg4]
            _ = -(36 * x * y) := by rw [Rat.neg_mul, Rat.neg_mul]
        have h3 : 9 * (9 * y * y) = 81 * y * y := by
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, rat_nine_mul_nine]
        rw [h1, h2, h3, Rat.sub_eq_add_neg]
      have hsq : (9 * x - 2 * y) * (9 * x - 2 * y) + 77 * (y * y) =
          81 * x * x - 36 * x * y + 81 * y * y := by
        rw [rat_sub_mul, rat_mul_sub, rat_mul_sub]
        have ha : (9 * x) * (9 * x) = 81 * x * x := by
          calc (9 * x) * (9 * x) = (9 * 9) * (x * x) := by
                rw [Rat.mul_assoc, rat_mul_left_comm x 9 x, ← Rat.mul_assoc]
            _ = 81 * x * x := by rw [rat_nine_mul_nine, Rat.mul_assoc]
        have hb : (9 * x) * (2 * y) + (2 * y) * (9 * x) = 36 * x * y := by
          have hm1 : (9 * x) * (2 * y) = 18 * x * y := by
            calc (9 * x) * (2 * y) = (9 * 2) * (x * y) := by
                  rw [Rat.mul_assoc, rat_mul_left_comm x 2 y, ← Rat.mul_assoc]
              _ = 18 * x * y := by rw [rat_nine_mul_two, Rat.mul_assoc]
          rw [Rat.mul_comm (2 * y) (9 * x), hm1, ← Rat.add_mul, ← Rat.add_mul, rat_18_add_18]
        have hc : (2 * y) * (2 * y) = 4 * (y * y) := by
          calc (2 * y) * (2 * y) = (2 * 2) * (y * y) := by
                rw [Rat.mul_assoc, rat_mul_left_comm y 2 y, ← Rat.mul_assoc]
            _ = 4 * (y * y) := by rw [rat_two_mul_two]
        have hd : 4 * (y * y) + 77 * (y * y) = 81 * y * y := by
          rw [← Rat.add_mul, rat_4_add_77, Rat.mul_assoc]
        rw [ha, hc]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        calc 81 * x * x + -(9 * x * (2 * y)) + (-(2 * y * (9 * x)) + 4 * (y * y)) + 77 * (y * y)
            = 81 * x * x + (-(9 * x * (2 * y)) + -(2 * y * (9 * x))) + (4 * (y * y) + 77 * (y * y)) := by
                simp only [Rat.add_assoc]
          _ = 81 * x * x + -(9 * x * (2 * y) + 2 * y * (9 * x)) + (4 * (y * y) + 77 * (y * y)) := by
                rw [Rat.neg_add]
          _ = 81 * x * x + -(36 * x * y) + 81 * y * y := by rw [hb, hd]
      rw [h9x, hsq]
    have hrhs_pos : 0 < (9 * x - 2 * y) * (9 * x - 2 * y) + 77 * (y * y) := by
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by cases hnz with | inl hx => exact hx | inr h => exact False.elim (h hy)
        have h9x_ne : 9 * x - 2 * y ≠ 0 := by
          rw [hy, Rat.mul_zero, rat_sub_zero]
          intro hz
          rcases Rat.mul_eq_zero.mp hz with h | h
          · exact rat_nine_ne_zero h
          · exact hx h
        exact rat_add_pos_of_pos_nonneg (rat_sq_pos_of_ne_zero h9x_ne)
          (Rat.mul_nonneg (Rat.le_of_lt rat_77_pos) (rat_sq_nonneg y))
      · exact rat_add_pos_of_nonneg_pos (rat_sq_nonneg _)
          (Rat.mul_pos rat_77_pos (rat_sq_pos_of_ne_zero hy))
    rw [← hdecomp] at hrhs_pos
    exact rat_pos_of_mul_pos_pos rat_nine_pos hrhs_pos
  · have hval : sym2Quad 1 2 1 1 (-1) = (-2 : Int) := by
      simp only [sym2Quad, Rat.mul_one, Rat.mul_neg, Rat.neg_neg]
      rw [← Rat.intCast_ofNat (a := 1), ← Rat.intCast_ofNat (a := 2),
          ← Rat.intCast_mul, ← Rat.intCast_neg, ← Rat.intCast_add, ← Rat.intCast_add]
      rfl
    rw [hval]
    change Rat.blt (-2) 0 = true
    unfold Rat.blt
    decide

/-- Theorem 1.4 (Universal Gap-Closing Blindness of Moment SDPs `M^H, M^G, M~^Delta`):
For a 4-level quantum Hamiltonian `H = diag(0, delta, E2, E3)` with
`0 < delta < target < E2`, `target < E3`, and trial excitations
`O1|0> = |delta> + b|E2>`, `O2|0> = |E3>`, whenever
`target^2 < 4 * b^2 * E2 * (E2 - target)`, ALL THREE matrices `M^H`, `M^G`, and
`M~^Delta` are strictly positive definite simultaneously for EVERY `0 < delta < target`
(including arbitrarily small `delta -> 0+`). -/
theorem bootstrap_gap_closing_blindness
    (delta target E2 E3 b : Rat)
    (hdelta : 0 < delta)
    (hE2 : target < E2)
    (hE3 : target < E3)
    (htarget : 0 < target)
    (hadmix : target * target < 4 * (b * b * E2 * (E2 - target))) :
    ∀ x y : Rat, (x ≠ 0 ∨ y ≠ 0) →
      0 < (1 + b * b) * (x * x) + y * y ∧
      0 < (delta + b * b * E2) * (x * x) + E3 * (y * y) ∧
      0 < (delta * (delta - target) + b * b * E2 * (E2 - target)) * (x * x) +
          E3 * (E3 - target) * (y * y) := by
  intro x y hnz
  have hE2_pos : 0 < E2 := rat_lt_trans htarget hE2
  have hE3_pos : 0 < E3 := rat_lt_trans htarget hE3
  have hc1 : 0 < 1 + b * b := rat_add_pos_of_pos_nonneg rat_one_pos (rat_sq_nonneg b)
  have hc2 : 0 < delta + b * b * E2 :=
    rat_add_pos_of_pos_nonneg hdelta (Rat.mul_nonneg (rat_sq_nonneg b) (Rat.le_of_lt hE2_pos))
  have hc3 : 0 < delta * (delta - target) + b * b * E2 * (E2 - target) := by
    have hlow := rat_delta_gap_lower_bound delta target
    have h4 : 0 < 4 * (delta * (delta - target) + b * b * E2 * (E2 - target)) := by
      rw [Rat.mul_add]
      have hdiff : 0 < 4 * (b * b * E2 * (E2 - target)) - target * target :=
        rat_sub_pos_of_lt hadmix
      have hle : 4 * (b * b * E2 * (E2 - target)) - target * target ≤
          4 * (delta * (delta - target)) + 4 * (b * b * E2 * (E2 - target)) := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm]
        exact Rat.add_le_add_right.mpr hlow
      exact rat_lt_of_lt_of_le hdiff hle
    exact rat_pos_of_mul_pos_pos rat_four_pos h4
  have hc4 : 0 < E3 * (E3 - target) := Rat.mul_pos hE3_pos (rat_sub_pos_of_lt hE3)
  have pos_sum : ∀ {p q : Rat}, 0 < p → 0 < q → 0 < p * (x * x) + q * (y * y) := by
    intro p q hp hq
    cases hnz with
    | inl hx =>
      exact rat_add_pos_of_pos_nonneg (Rat.mul_pos hp (rat_sq_pos_of_ne_zero hx))
        (Rat.mul_nonneg (Rat.le_of_lt hq) (rat_sq_nonneg y))
    | inr hy =>
      exact rat_add_pos_of_nonneg_pos (Rat.mul_nonneg (Rat.le_of_lt hp) (rat_sq_nonneg x))
        (Rat.mul_pos hq (rat_sq_pos_of_ne_zero hy))
  refine ⟨?_, pos_sum hc2 hE3_pos, pos_sum hc3 hc4⟩
  have h1 := pos_sum hc1 rat_one_pos
  rwa [Rat.one_mul] at h1

/-- Theorem 1.5 (Sharp Resolution Converse):
If a trial operator maps purely onto the light state (`b = 0`) with `0 < delta < target`,
then `M~^Delta` detects the gap violation immediately on `(1, 0)`. -/
theorem mDelta_pure_light_mode_detects (delta target : Rat)
    (hpos : 0 < delta) (hlt : delta < target) :
    delta * (delta - target) < 0 :=
  rat_mul_neg_of_pos_neg hpos (by
    have h := rat_sub_pos_of_lt hlt
    have h' := Rat.add_lt_add_right (c := -(target - delta)).mpr h
    rw [Rat.add_neg_cancel, Rat.zero_add] at h'
    have heq : delta - target = -(target - delta) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rwa [heq])

/-! ## Section 2: Noncommutative SU(2) Adjugate Single-Trace Reduction (arXiv:2612.42170) -/

/-- Explicit noncommutative ring with additive involution (no commutativity assumed). -/
structure StarRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  star : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  neg_zero : neg zero = zero
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  neg_neg : ∀ a, neg (neg a) = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_neg : ∀ a, star (neg a) = neg (star a)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)

/-- 2x2 matrix over an arbitrary noncommutative ring `R`. -/
structure Mat2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

def Mat2.tr {R : Type} (S : StarRing R) (M : Mat2 R) : R := S.add M.a M.d

def Mat2.adj {R : Type} (S : StarRing R) (M : Mat2 R) : Mat2 R :=
  ⟨M.d, S.neg M.b, S.neg M.c, M.a⟩

def Mat2.add {R : Type} (S : StarRing R) (M N : Mat2 R) : Mat2 R :=
  ⟨S.add M.a N.a, S.add M.b N.b, S.add M.c N.c, S.add M.d N.d⟩

def Mat2.mul {R : Type} (S : StarRing R) (M N : Mat2 R) : Mat2 R :=
  ⟨S.add (S.mul M.a N.a) (S.mul M.b N.c),
   S.add (S.mul M.a N.b) (S.mul M.b N.d),
   S.add (S.mul M.c N.a) (S.mul M.d N.c),
   S.add (S.mul M.c N.b) (S.mul M.d N.d)⟩

def Mat2.scalar {R : Type} (S : StarRing R) (r : R) : Mat2 R :=
  ⟨r, S.zero, S.zero, r⟩

def Mat2.dag {R : Type} (S : StarRing R) (M : Mat2 R) : Mat2 R :=
  ⟨S.star M.a, S.star M.c, S.star M.b, S.star M.d⟩

/-- Theorem 2.1 (Liu eq. `adj_identity2`, L1214-1218):
`P + adj(P) = tr(P) * I_2` over ANY noncommutative ring `R`. -/
theorem su2_adj_sum {R : Type} (S : StarRing R) (P : Mat2 R) :
    Mat2.add S P (Mat2.adj S P) = Mat2.scalar S (Mat2.tr S P) := by
  simp only [Mat2.add, Mat2.adj, Mat2.scalar, Mat2.tr]
  rw [S.add_neg P.b, S.add_neg P.c, S.add_comm P.d P.a]

/-- Theorem 2.2 (Liu eq. `adj_identity1`, L1207-1211):
`tr(A) * tr(B) = tr(A B) + tr(adj(A) B)` over ANY noncommutative ring `R`. -/
theorem su2_adj_trace_product {R : Type} (S : StarRing R) (A B : Mat2 R) :
    S.add (Mat2.tr S (Mat2.mul S A B)) (Mat2.tr S (Mat2.mul S (Mat2.adj S A) B)) =
      S.mul (Mat2.tr S A) (Mat2.tr S B) := by
  simp only [Mat2.tr, Mat2.mul, Mat2.adj, S.neg_mul]
  let p1 := S.mul A.a B.a
  let p2 := S.mul A.b B.c
  let p3 := S.mul A.c B.b
  let p4 := S.mul A.d B.d
  let p5 := S.mul A.d B.a
  let p6 := S.mul A.a B.d
  have hstep1 : S.add (S.add p1 p2) (S.add p5 (S.neg p2)) = S.add p1 p5 := by
    calc S.add (S.add p1 p2) (S.add p5 (S.neg p2))
        = S.add p1 (S.add p2 (S.add (S.neg p2) p5)) := by
            rw [S.add_assoc p1 p2, S.add_comm p5 (S.neg p2)]
      _ = S.add p1 (S.add (S.add p2 (S.neg p2)) p5) := by rw [← S.add_assoc p2 (S.neg p2) p5]
      _ = S.add p1 p5 := by rw [S.add_neg p2, S.zero_add]
  have hstep2 : S.add (S.add p3 p4) (S.add (S.neg p3) p6) = S.add p4 p6 := by
    calc S.add (S.add p3 p4) (S.add (S.neg p3) p6)
        = S.add p4 (S.add p3 (S.add (S.neg p3) p6)) := by
            rw [S.add_comm p3 p4, S.add_assoc p4 p3]
      _ = S.add p4 (S.add (S.add p3 (S.neg p3)) p6) := by rw [← S.add_assoc p3 (S.neg p3) p6]
      _ = S.add p4 p6 := by rw [S.add_neg p3, S.zero_add]
  have swap4 : ∀ x1 x2 x3 x4 : R,
      S.add (S.add x1 x2) (S.add x3 x4) = S.add (S.add x1 x3) (S.add x2 x4) := by
    intro x1 x2 x3 x4
    rw [S.add_assoc x1 x2, S.add_comm x2 (S.add x3 x4), S.add_assoc x3 x4 x2,
        S.add_comm x4 x2, ← S.add_assoc x1 x3]
  have hL :
      S.add (S.add (S.add p1 p2) (S.add p3 p4))
            (S.add (S.add p5 (S.neg p2)) (S.add (S.neg p3) p6)) =
      S.add (S.add p1 p6) (S.add p5 p4) := by
    calc S.add (S.add (S.add p1 p2) (S.add p3 p4))
               (S.add (S.add p5 (S.neg p2)) (S.add (S.neg p3) p6))
        = S.add (S.add (S.add p1 p2) (S.add p5 (S.neg p2)))
                (S.add (S.add p3 p4) (S.add (S.neg p3) p6)) := swap4 _ _ _ _
      _ = S.add (S.add p1 p5) (S.add p4 p6) := by rw [hstep1, hstep2]
      _ = S.add (S.add p1 p6) (S.add p5 p4) := by
            rw [S.add_comm p4 p6]; exact swap4 p1 p5 p6 p4
  have hR : S.mul (S.add A.a A.d) (S.add B.a B.d) = S.add (S.add p1 p6) (S.add p5 p4) := by
    rw [S.add_mul, S.mul_add, S.mul_add]
  exact hL.trans hR.symm

/-- Theorem 2.3 (Liu noncommutative adjugate product formula, L1233):
`(adj(M1 * M2))_{alpha,gamma} = sum_beta (adj M1)_{beta,gamma} (adj M2)_{alpha,beta}`
over ANY noncommutative ring `R`. -/
theorem su2_adj_mul_noncomm {R : Type} (S : StarRing R) (M1 M2 : Mat2 R) :
    Mat2.adj S (Mat2.mul S M1 M2) =
      let A1 := Mat2.adj S M1
      let A2 := Mat2.adj S M2
      ⟨S.add (S.mul A1.a A2.a) (S.mul A1.c A2.b),
       S.add (S.mul A1.b A2.a) (S.mul A1.d A2.b),
       S.add (S.mul A1.a A2.c) (S.mul A1.c A2.d),
       S.add (S.mul A1.b A2.c) (S.mul A1.d A2.d)⟩ := by
  simp only [Mat2.adj, Mat2.mul]
  have hnn : ∀ u v : R, S.mul (S.neg u) (S.neg v) = S.mul u v := by
    intro u v; rw [S.neg_mul, S.mul_neg, S.neg_neg]
  simp only [hnn, S.neg_mul, S.mul_neg, S.neg_add]
  rw [S.add_comm (S.mul M1.d M2.d) (S.mul M1.c M2.b)]
  rw [S.add_comm (S.neg (S.mul M1.b M2.d)) (S.neg (S.mul M1.a M2.b))]
  rw [S.add_comm (S.neg (S.mul M1.d M2.c)) (S.neg (S.mul M1.c M2.a))]
  rw [S.add_comm (S.mul M1.b M2.c) (S.mul M1.a M2.a)]

/-- Theorem 2.4 (Liu single-trace doubling identities for `M~^Delta`, L3083-3098):
With `P~_i = P_i + adj(P_i) = tr(P_i) * I_2`, over ANY noncommutative `*`-ring `R`. -/
theorem su2_single_trace_doubling {R : Type} (S : StarRing R) (P1 P2 : Mat2 R) :
    let P1t := Mat2.add S P1 (Mat2.adj S P1)
    let P2t := Mat2.add S P2 (Mat2.adj S P2)
    let rhs := S.mul (S.star (Mat2.tr S P1)) (Mat2.tr S P2)
    Mat2.tr S (Mat2.mul S (Mat2.dag S P1t) P2t) = S.add rhs rhs ∧
    Mat2.tr S (Mat2.mul S (Mat2.dag S P1) P2t) = rhs := by
  intro P1t P2t rhs
  have h1 : P1t = Mat2.scalar S (Mat2.tr S P1) := su2_adj_sum S P1
  have h2 : P2t = Mat2.scalar S (Mat2.tr S P2) := su2_adj_sum S P2
  have hstar_zero : S.star S.zero = S.zero := by
    have hz : S.add (S.star S.zero) (S.star S.zero) = S.star S.zero := by
      rw [← S.star_add, S.zero_add]
    have h := congrArg (fun x => S.add x (S.neg (S.star S.zero))) hz
    simp only [S.add_assoc, S.add_neg, S.add_zero] at h
    exact h
  have hzero_mul : ∀ x : R, S.mul S.zero x = S.zero := by
    intro x
    have hz : S.add (S.mul S.zero x) (S.mul S.zero x) = S.mul S.zero x := by
      rw [← S.add_mul, S.zero_add]
    have h := congrArg (fun t => S.add t (S.neg (S.mul S.zero x))) hz
    simp only [S.add_assoc, S.add_neg, S.add_zero] at h
    exact h
  constructor
  · rw [h1, h2]
    simp only [Mat2.dag, Mat2.scalar, Mat2.mul, Mat2.tr, hstar_zero,
      S.mul_zero, hzero_mul, S.add_zero, S.zero_add]
    rfl
  · rw [h2]
    simp only [Mat2.dag, Mat2.scalar, Mat2.mul, Mat2.tr, S.mul_zero, S.add_zero, S.zero_add]
    change S.add (S.mul (S.star P1.a) (Mat2.tr S P2)) (S.mul (S.star P1.d) (Mat2.tr S P2)) =
      S.mul (S.star (S.add P1.a P1.d)) (Mat2.tr S P2)
    rw [S.star_add, S.add_mul]

/-! ## Section 3: Exact U(1) Odd-`E` Reduction Algebra (arXiv:2612.42170, App. A.1) -/

/-- Pure-link word in a U(1) lattice gauge theory: `(true, l)` is `U_l`,
`(false, l)` is `U_{lbar} = U_l^dag`. -/
abbrev LinkWord := List (Bool × Nat)

/-- Net overlapping link multiplicity `n_l(Phi) - n_{lbar}(Phi)` (Liu eq. 1694-1699). -/
def linkCharge (l : Nat) : LinkWord → Int
  | [] => 0
  | (b, l') :: rest =>
    (if l' = l then (if b then (1 : Int) else -1) else 0) + linkCharge l rest

theorem linkCharge_append (l : Nat) (w1 w2 : LinkWord) :
    linkCharge l (w1 ++ w2) = linkCharge l w1 + linkCharge l w2 := by
  induction w1 with
  | nil => simp [linkCharge]
  | cons g rest ih =>
    simp only [List.cons_append, linkCharge, ih]
    omega

/-- Abstract noncommutative U(1) Kogut-Susskind operator algebra (Liu eq. 935-938). -/
structure U1Alg (A : Type) where
  zero : A
  one : A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  zsmul : Int → A → A
  E : Nat → A
  U : Bool → Nat → A
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_sub : ∀ x y z, mul x (sub y z) = sub (mul x y) (mul x z)
  sub_mul : ∀ x y z, mul (sub x y) z = sub (mul x z) (mul y z)
  mul_zsmul : ∀ n x y, mul x (zsmul n y) = zsmul n (mul x y)
  zsmul_mul : ∀ n x y, mul (zsmul n x) y = zsmul n (mul x y)
  zsmul_zero : ∀ x, zsmul 0 x = zero
  zsmul_add : ∀ n m x, zsmul (n + m) x = add (zsmul n x) (zsmul m x)
  sub_self : ∀ x, sub x x = zero
  sub_split : ∀ u v w, sub u w = add (sub u v) (sub v w)
  comm_E_U : ∀ l b l',
    sub (mul (E l) (U b l')) (mul (U b l') (E l)) =
      zsmul (if l' = l then (if b then (1 : Int) else -1) else 0) (U b l')
  comm_E_E : ∀ l l', mul (E l) (E l') = mul (E l') (E l)
  comm_U_U : ∀ b1 l1 b2 l2, mul (U b1 l1) (U b2 l2) = mul (U b2 l2) (U b1 l1)

def evalWord {A : Type} (alg : U1Alg A) : LinkWord → A
  | [] => alg.one
  | (b, l') :: rest => alg.mul (alg.U b l') (evalWord alg rest)

theorem evalWord_append {A : Type} (alg : U1Alg A) (w1 w2 : LinkWord) :
    evalWord alg (w1 ++ w2) = alg.mul (evalWord alg w1) (evalWord alg w2) := by
  induction w1 with
  | nil => simp [evalWord, alg.one_mul]
  | cons g rest ih => simp only [List.cons_append, evalWord, ih, alg.mul_assoc]

private theorem alg_comm_leibniz {A : Type} (alg : U1Alg A)
    (e x y : A) (c1 c2 : Int)
    (h1 : alg.sub (alg.mul e x) (alg.mul x e) = alg.zsmul c1 x)
    (h2 : alg.sub (alg.mul e y) (alg.mul y e) = alg.zsmul c2 y) :
    alg.sub (alg.mul e (alg.mul x y)) (alg.mul (alg.mul x y) e) =
      alg.zsmul (c1 + c2) (alg.mul x y) := by
  have ht1 : alg.sub (alg.mul (alg.mul e x) y) (alg.mul (alg.mul x e) y) =
      alg.zsmul c1 (alg.mul x y) := by
    rw [← alg.sub_mul, h1, alg.zsmul_mul]
  have ht2 : alg.sub (alg.mul x (alg.mul e y)) (alg.mul x (alg.mul y e)) =
      alg.zsmul c2 (alg.mul x y) := by
    rw [← alg.mul_sub, h2, alg.mul_zsmul]
  rw [← alg.mul_assoc e x y, alg.mul_assoc x y e]
  rw [alg.sub_split (alg.mul (alg.mul e x) y) (alg.mul (alg.mul x e) y) (alg.mul x (alg.mul y e))]
  rw [ht1, alg.mul_assoc x e y, ht2, ← alg.zsmul_add]

/-- Theorem 3.1 (U(1) single-`E` commutator identity, Liu eq. 3316):
`[E_l, Phi] = (n_l(Phi) - n_{lbar}(Phi)) * Phi` for every pure-link word `Phi`. -/
theorem u1_single_e_comm {A : Type} (alg : U1Alg A) (l : Nat) (phi : LinkWord) :
    alg.sub (alg.mul (alg.E l) (evalWord alg phi))
            (alg.mul (evalWord alg phi) (alg.E l)) =
      alg.zsmul (linkCharge l phi) (evalWord alg phi) := by
  induction phi with
  | nil =>
    simp only [evalWord, linkCharge, alg.mul_one, alg.one_mul, alg.sub_self, alg.zsmul_zero]
  | cons g rest ih =>
    simp only [evalWord, linkCharge]
    exact alg_comm_leibniz alg (alg.E l) (alg.U g.1 g.2) (evalWord alg rest)
      (if g.2 = l then (if g.1 then (1 : Int) else -1) else 0)
      (linkCharge l rest)
      (alg.comm_E_U l g.1 g.2) ih

/-- Theorem 3.2 (U(1) single-`E` reduction formula, Liu eq. 1687-1690 & 3329-3332):
For ANY rational expectation `exp : A -> Rat` respecting subtraction, `Int`-scaling,
and odd-`E` charge-conjugation reversal `exp (E_l Phi) = - exp (Phi E_l)`:
`exp (E_l Phi) = ((n_l(Phi) - n_{lbar}(Phi)) / 2) * exp (Phi)`. -/
theorem u1_single_e_reduction {A : Type} (alg : U1Alg A)
    (exp : A → Rat)
    (exp_sub : ∀ x y, exp (alg.sub x y) = exp x - exp y)
    (exp_zsmul : ∀ n x, exp (alg.zsmul n x) = (n : Rat) * exp x)
    (l : Nat) (phi : LinkWord)
    (hQ : exp (alg.mul (alg.E l) (evalWord alg phi)) =
          - exp (alg.mul (evalWord alg phi) (alg.E l))) :
    exp (alg.mul (alg.E l) (evalWord alg phi)) =
      ((linkCharge l phi : Rat) / 2) * exp (evalWord alg phi) := by
  have hcomm := u1_single_e_comm alg l phi
  have hexp := congrArg exp hcomm
  rw [exp_sub, exp_zsmul] at hexp
  have h2 : (2 : Rat) * exp (alg.mul (alg.E l) (evalWord alg phi)) =
      (linkCharge l phi : Rat) * exp (evalWord alg phi) := by
    rw [Rat.sub_eq_add_neg, ← hQ] at hexp
    calc (2 : Rat) * exp (alg.mul (alg.E l) (evalWord alg phi))
        = (1 + 1) * exp (alg.mul (alg.E l) (evalWord alg phi)) := by rw [rat_one_add_one]
      _ = exp (alg.mul (alg.E l) (evalWord alg phi)) +
          exp (alg.mul (alg.E l) (evalWord alg phi)) := by rw [Rat.add_mul, Rat.one_mul]
      _ = (linkCharge l phi : Rat) * exp (evalWord alg phi) := hexp
  have hinv := congrArg (fun t => (2 : Rat)⁻¹ * t) h2
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 rat_two_ne_zero, Rat.one_mul] at hinv
  rw [Rat.div_def, Rat.mul_assoc, rat_mul_left_comm (linkCharge l phi : Rat) (2 : Rat)⁻¹]
  exact hinv

/-- Theorem 3.3 (General `k`-`E` replacement shift arithmetic, Liu eq. 1704-1720):
`delta_i = n_{l_i}(suffix) - n_{l_i}(prefix)` reproduces `linkCharge` at `k = 1`
and shifts by `2 * linkCharge l mid` when moving an insertion across segment `mid`. -/
def u1MultiEShift (l : Nat) (pref suff : LinkWord) : Int :=
  linkCharge l suff - linkCharge l pref

theorem u1_multi_e_shift_k1 (l : Nat) (phi : LinkWord) :
    u1MultiEShift l [] phi = linkCharge l phi := by
  unfold u1MultiEShift
  rw [linkCharge]
  omega

theorem u1_multi_e_shift_step (l : Nat) (pref mid suff : LinkWord) :
    u1MultiEShift l pref (mid ++ suff) - u1MultiEShift l (pref ++ mid) suff =
      2 * linkCharge l mid := by
  simp only [u1MultiEShift, linkCharge_append]
  omega

/-! ## Section 4: Conductance / Feshbach Schur-Complement Gap Persistence (arXiv:2612.30552) -/

/-- Theorem 4.1 (Exact Conductance / Schur-Complement Gap Persistence Iff,
Shabir main.tex L719-720, L12403-12404, L13758-13759):
`(∀ u w, A u^2 + gamma w^2 - 2 c u w >= h (u^2 + w^2))` iff
`A >= h ∧ gamma >= h ∧ c^2 <= (A - h) * (gamma - h)`. -/
theorem schur_gap_iff (A gamma c h : Rat) :
    (∀ u w : Rat,
      h * (u * u + w * w) ≤ A * (u * u) + gamma * (w * w) - 2 * c * u * w) ↔
    (h ≤ A ∧ h ≤ gamma ∧ c * c ≤ (A - h) * (gamma - h)) := by
  have qeq : ∀ u w : Rat,
      (A * (u * u) + gamma * (w * w) - 2 * c * u * w) - h * (u * u + w * w) =
        (A - h) * (u * u) - 2 * c * u * w + (gamma - h) * (w * w) := by
    intro u w
    rw [Rat.mul_add, rat_sub_mul, rat_sub_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    let x1 := A * (u * u)
    let x2 := gamma * (w * w)
    let x3 := -(2 * c * u * w)
    let x4 := -(h * (u * u))
    let x5 := -(h * (w * w))
    change x1 + x2 + x3 + (x4 + x5) = x1 + x4 + x3 + (x2 + x5)
    have hmid : x2 + (x3 + (x4 + x5)) = x4 + (x3 + (x2 + x5)) := by
      rw [← Rat.add_assoc x3 x4 x5, Rat.add_comm x3 x4, Rat.add_assoc x4 x3 x5,
          ← Rat.add_assoc x2 x4 (x3 + x5), Rat.add_comm x2 x4,
          Rat.add_assoc x4 x2 (x3 + x5), ← Rat.add_assoc x2 x3 x5,
          Rat.add_comm x2 x3, Rat.add_assoc x3 x2 x5]
    rw [Rat.add_assoc x1 x2 x3, Rat.add_assoc x1 (x2 + x3) (x4 + x5),
        Rat.add_assoc x2 x3 (x4 + x5), hmid,
        ← Rat.add_assoc x1 x4 (x3 + (x2 + x5)),
        ← Rat.add_assoc (x1 + x4) x3 (x2 + x5)]
  constructor
  · intro hall
    have hA : h ≤ A := by
      have h1 := hall 1 0
      simp only [Rat.mul_one, Rat.mul_zero, Rat.add_zero, rat_sub_zero] at h1
      exact h1
    have hg : h ≤ gamma := by
      have h2 := hall 0 1
      simp only [Rat.mul_one, Rat.mul_zero, Rat.zero_add, rat_sub_zero] at h2
      exact h2
    have hdet : c * c ≤ (A - h) * (gamma - h) := by
      have ha : 0 ≤ A - h := rat_sub_nonneg_of_le hA
      have hg0 : 0 ≤ gamma - h := rat_sub_nonneg_of_le hg
      cases rat_eq_or_lt_of_le ha with
      | inl haz =>
        have hc0 : c = 0 := by
          by_cases hcn : c = 0
          · exact hcn
          · have hspec := hall ((gamma - h) + 1) c
            have hdiff := rat_sub_nonneg_of_le hspec
            rw [qeq, ← haz, Rat.zero_mul, rat_zero_sub] at hdiff
            let g := gamma - h
            have hrew : -(2 * c * (g + 1) * c) + g * (c * c) = -((g + 2) * (c * c)) := by
              have h1 : 2 * c * (g + 1) * c = (2 * g + 2) * (c * c) := by
                calc 2 * c * (g + 1) * c
                    = 2 * (g + 1) * (c * c) := by
                        rw [Rat.mul_assoc 2 c (g + 1), Rat.mul_comm c (g + 1),
                            ← Rat.mul_assoc 2 (g + 1) c, Rat.mul_assoc]
                  _ = (2 * g + 2) * (c * c) := by rw [Rat.mul_add, Rat.mul_one]
              have hcomb : (g + 2) + g = 2 * g + 2 := by
                rw [Rat.add_assoc, Rat.add_comm 2 g, ← Rat.add_assoc]
                have hgg : g + g = 2 * g := by
                  calc g + g = (1 + 1) * g := by rw [Rat.add_mul, Rat.one_mul]
                    _ = 2 * g := by rw [rat_one_add_one]
                rw [hgg]
              rw [h1]
              calc -((2 * g + 2) * (c * c)) + g * (c * c)
                  = -(((g + 2) + g) * (c * c)) + g * (c * c) := by rw [hcomb]
                _ = -((g + 2) * (c * c)) + -(g * (c * c)) + g * (c * c) := by
                      rw [Rat.add_mul, Rat.neg_add]
                _ = -((g + 2) * (c * c)) := by
                      rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
            have hdiff' : 0 ≤ -((g + 2) * (c * c)) := by
              change 0 ≤ -(2 * c * (g + 1) * c) + g * (c * c) at hdiff
              rwa [hrew] at hdiff
            have hpos : 0 < (g + 2) * (c * c) :=
              Rat.mul_pos (rat_add_pos_of_nonneg_pos hg0 rat_two_pos) (rat_sq_pos_of_ne_zero hcn)
            have hlt : -((g + 2) * (c * c)) < 0 :=
              rat_lt_of_sub_pos (a := -((g + 2) * (c * c))) (b := 0)
                (by rwa [rat_zero_sub, Rat.neg_neg])
            exact False.elim (Rat.not_lt.mpr hdiff' hlt)
        rw [hc0, Rat.zero_mul, ← haz, Rat.zero_mul]
        exact Rat.le_refl
      | inr hap =>
        have hspec := hall c (A - h)
        have hdiff := rat_sub_nonneg_of_le hspec
        rw [qeq] at hdiff
        have hfact : ∀ a g : Rat,
            a * (c * c) - 2 * c * c * a + g * (a * a) = a * (a * g - c * c) := by
          intro a g
          have t1 : a * (c * c) - 2 * c * c * a = -(a * (c * c)) := by
            have hc2 : 2 * c * c * a = a * (c * c) + a * (c * c) := by
              calc 2 * c * c * a = (2 * (c * c)) * a := by rw [Rat.mul_assoc 2 c c]
                _ = a * (2 * (c * c)) := Rat.mul_comm _ _
                _ = a * ((1 + 1) * (c * c)) := by rw [rat_one_add_one]
                _ = a * (c * c) + a * (c * c) := by rw [Rat.add_mul, Rat.one_mul, Rat.mul_add]
            rw [hc2, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc,
                Rat.add_neg_cancel, Rat.zero_add]
          have t2 : g * (a * a) = a * (a * g) := by
            rw [Rat.mul_comm g (a * a), Rat.mul_assoc, Rat.mul_comm a g]
          rw [t1, rat_mul_sub, Rat.sub_eq_add_neg, Rat.add_comm, t2]
        rw [hfact (A - h) (gamma - h)] at hdiff
        exact rat_le_of_sub_nonneg (rat_nonneg_of_mul_nonneg_pos hap hdiff)
    exact ⟨hA, hg, hdet⟩
  · rintro ⟨hA, hg, hdet⟩ u w
    have ha : 0 ≤ A - h := rat_sub_nonneg_of_le hA
    have hg0 : 0 ≤ gamma - h := rat_sub_nonneg_of_le hg
    have hD : 0 ≤ (A - h) * (gamma - h) - c * c := rat_sub_nonneg_of_le hdet
    apply rat_le_of_sub_nonneg
    rw [qeq]
    cases rat_eq_or_lt_of_le ha with
    | inl haz =>
      have hc0 : c = 0 := by
        have hcc : c * c ≤ 0 := by
          have h0 : (A - h) * (gamma - h) = 0 := by rw [← haz, Rat.zero_mul]
          rwa [h0] at hdet
        rcases Rat.mul_eq_zero.mp (Rat.le_antisymm hcc (rat_sq_nonneg c)) with hx | hx <;> exact hx
      rw [← haz, hc0, Rat.zero_mul, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul,
          rat_sub_zero, Rat.zero_add]
      exact Rat.mul_nonneg hg0 (rat_sq_nonneg w)
    | inr hap =>
      have hsq_id : ∀ a g : Rat,
          a * (a * (u * u) - 2 * c * u * w + g * (w * w)) =
            (a * u - c * w) * (a * u - c * w) + (a * g - c * c) * (w * w) := by
        intro a g
        rw [Rat.mul_add, rat_mul_sub, rat_sub_mul, rat_mul_sub, rat_mul_sub]
        have t1 : a * (a * (u * u)) = (a * u) * (a * u) := by
          rw [Rat.mul_assoc a u, rat_mul_left_comm u a u, ← Rat.mul_assoc a a]
        have t2 : a * (2 * c * u * w) = (a * u) * (c * w) + (c * w) * (a * u) := by
          have hterm : (a * u) * (c * w) = a * (c * u * w) := by
            rw [Rat.mul_assoc a u, rat_mul_left_comm u c w, ← Rat.mul_assoc c u w]
          rw [Rat.mul_comm (c * w) (a * u), hterm, ← Rat.mul_add]
          have h2c : c * u * w + c * u * w = 2 * c * u * w := by
            calc c * u * w + c * u * w
                = (1 + 1) * (c * u * w) := by rw [Rat.add_mul, Rat.one_mul]
              _ = 2 * (c * u * w) := by rw [rat_one_add_one]
              _ = 2 * c * u * w := by rw [← Rat.mul_assoc, ← Rat.mul_assoc]
          rw [h2c]
        have t3 : (c * w) * (c * w) + (a * g - c * c) * (w * w) = a * (g * (w * w)) := by
          have hcw : (c * w) * (c * w) = (c * c) * (w * w) := by
            rw [Rat.mul_assoc c w, rat_mul_left_comm w c w, ← Rat.mul_assoc]
          rw [hcw, rat_sub_mul, Rat.add_comm ((c * c) * (w * w)), Rat.sub_eq_add_neg,
              Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.mul_assoc]
        rw [t1, t2]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        let q1 := (a * u) * (a * u)
        let q2 := -((a * u) * (c * w))
        let q3 := -((c * w) * (a * u))
        let q4 := (c * w) * (c * w)
        let q5 := (a * g + -(c * c)) * (w * w)
        have hrew3 : q4 + q5 = a * (g * (w * w)) := by
          change (c * w) * (c * w) + (a * g + -(c * c)) * (w * w) = a * (g * (w * w))
          rw [← Rat.sub_eq_add_neg]
          exact t3
        change q1 + (q2 + q3) + a * (g * (w * w)) = q1 + q2 + (q3 + q4) + q5
        rw [← hrew3]
        simp only [Rat.add_assoc]
      have hnn : 0 ≤ (A - h) * ((A - h) * (u * u) - 2 * c * u * w + (gamma - h) * (w * w)) := by
        rw [hsq_id (A - h) (gamma - h)]
        exact Rat.add_nonneg (rat_sq_nonneg _) (Rat.mul_nonneg hD (rat_sq_nonneg w))
      exact rat_nonneg_of_mul_nonneg_pos hap hnn

/-- Theorem 4.2 (Counterexample when eliminated-sector coercivity fails, `gamma < h`). -/
theorem schur_gap_fails_low_gamma (A gamma c h : Rat) (hlow : gamma < h) :
    A * (0 * 0) + gamma * (1 * 1) - 2 * c * 0 * 1 < h * (0 * 0 + 1 * 1) := by
  simp only [Rat.mul_zero, Rat.mul_one, Rat.zero_add, rat_sub_zero]
  exact hlow

/-- Theorem 4.3 (Feshbach matching-scale root positivity, Shabir cor. 13612-13626). -/
theorem feshbach_matching_gap_pos (alpha gamma eps m : Rat)
    (ha : 0 < alpha) (hg : 0 < gamma)
    (hchar : m * m - (alpha + gamma) * m + (alpha * gamma - eps * eps) = 0)
    (hma : m ≤ alpha) :
    (eps * eps < alpha * gamma → 0 < m) ∧
    (eps * eps = alpha * gamma → m = 0) := by
  have hfact : (alpha - m) * (gamma - m) = eps * eps := by
    have hprod : (alpha - m) * (gamma - m) - eps * eps =
        m * m - (alpha + gamma) * m + (alpha * gamma - eps * eps) := by
      rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.add_mul]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [Rat.mul_comm m gamma]
      let x1 := alpha * gamma
      let x2 := -(alpha * m)
      let x3 := -(gamma * m)
      let x4 := m * m
      let x5 := -(eps * eps)
      change x1 + x2 + (x3 + x4) + x5 = x4 + (x2 + x3) + (x1 + x5)
      calc x1 + x2 + (x3 + x4) + x5
          = x1 + (x2 + x3) + x4 + x5 := by simp only [Rat.add_assoc]
        _ = x4 + (x2 + x3) + (x1 + x5) := by
              rw [Rat.add_comm x1 (x2 + x3), Rat.add_assoc (x2 + x3) x1 x4,
                  Rat.add_comm x1 x4, ← Rat.add_assoc (x2 + x3) x4 x1,
                  Rat.add_comm (x2 + x3) x4, Rat.add_assoc]
    have h0 : (alpha - m) * (gamma - m) - eps * eps = 0 := by rwa [hprod]
    have h := congrArg (fun t => t + eps * eps) h0
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h
    exact h
  constructor
  · intro hlt
    cases Rat.le_total (a := 0) (b := m) with
    | inl hm0 =>
      exact Rat.lt_of_le_of_ne hm0 (by
        intro hz
        rw [← hz, rat_sub_zero, rat_sub_zero] at hfact
        rw [hfact] at hlt
        exact Rat.lt_irrefl hlt)
    | inr hmn =>
      have hnegm : 0 ≤ -m := by
        have h := Rat.add_le_add_right (c := -m).mpr hmn
        rw [Rat.add_neg_cancel, Rat.zero_add] at h
        exact h
      have hge1 : alpha ≤ alpha - m := by
        have h := Rat.add_le_add_left (c := alpha).mpr hnegm
        rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at h
      have hge2 : gamma ≤ gamma - m := by
        have h := Rat.add_le_add_left (c := gamma).mpr hnegm
        rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at h
      have hbig : alpha * gamma ≤ (alpha - m) * (gamma - m) :=
        Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_left hge2 (Rat.le_of_lt ha))
          (Rat.mul_le_mul_of_nonneg_right hge1 (Rat.le_trans (Rat.le_of_lt hg) hge2))
      rw [hfact] at hbig
      exact False.elim (Rat.not_lt.mpr hbig hlt)
  · intro heq
    rw [heq] at hfact
    cases rat_eq_or_lt_of_le hma with
    | inl hma_eq =>
      rw [hma_eq, Rat.sub_self, Rat.zero_mul] at hfact
      exact False.elim (Rat.lt_irrefl (hfact.symm ▸ Rat.mul_pos ha hg))
    | inr hma_lt =>
      have hprod : m * (alpha + gamma - m) = 0 := by
        have hrew : m * (alpha + gamma - m) =
            -(m * m - (alpha + gamma) * m + (alpha * gamma - alpha * gamma)) := by
          rw [Rat.sub_self, Rat.add_zero, rat_mul_sub, Rat.mul_comm m (alpha + gamma)]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
        rw [heq] at hchar
        rw [hrew, hchar, Rat.neg_zero]
      have hsum_pos : 0 < alpha + gamma - m := by
        have hrew : alpha + gamma - m = (alpha - m) + gamma := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
              Rat.add_comm gamma, ← Rat.add_assoc]
        rw [hrew]
        exact rat_add_pos_of_pos_nonneg (rat_sub_pos_of_lt hma_lt) (Rat.le_of_lt hg)
      rcases Rat.mul_eq_zero.mp hprod with hm0 | hbad
      · exact hm0
      · exact False.elim (Rat.lt_irrefl (hbad ▸ hsum_pos))

/-! ## Section 5: SU(2) Glueball Threshold-Matrix Bounds (arXiv:2612.00849, Lemma `thresholdmatrix`) -/

/-- Theorem 5.1 (Sharp lower bound `6 - 8s + 12s^2 >= 14/3`, Misumi L1817 & L1828,
attained at `s = 1/3`). -/
theorem misumi_light_diag_min (s : Rat) :
    (14 : Rat) / 3 ≤ 6 - 8 * s + 12 * (s * s) := by
  have h123 : (12 : Rat) * ((1 : Rat) / 3) = 4 := by
    have h12 : (12 : Rat) = 4 * 3 := by
      rw [← Rat.intCast_ofNat (a := 12), ← Rat.intCast_ofNat (a := 4),
          ← Rat.intCast_ofNat (a := 3), ← Rat.intCast_mul]; rfl
    rw [h12, Rat.mul_assoc, rat_mul_div_cancel 1 3 rat_three_ne_zero, Rat.mul_one]
  have hid : 6 - 8 * s + 12 * (s * s) - (14 : Rat) / 3 =
      12 * ((s - (1 : Rat) / 3) * (s - (1 : Rat) / 3)) := by
    rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, rat_mul_sub, rat_mul_sub, rat_mul_sub]
    have h2 : (12 : Rat) * (s * ((1 : Rat) / 3)) = 4 * s := by
      rw [← Rat.mul_assoc, Rat.mul_comm 12 s, Rat.mul_assoc, h123, Rat.mul_comm]
    have h3 : (12 : Rat) * (((1 : Rat) / 3) * s) = 4 * s := by
      rw [← Rat.mul_assoc, h123]
    have h4 : (12 : Rat) * (((1 : Rat) / 3) * ((1 : Rat) / 3)) = (4 : Rat) / 3 := by
      rw [← Rat.mul_assoc, h123, Rat.div_def, Rat.div_def, Rat.one_mul]
    have h6 : (6 : Rat) + -((14 : Rat) / 3) = (4 : Rat) / 3 := by
      have hmul : (3 : Rat) * ((6 : Rat) + -((14 : Rat) / 3)) = (3 : Rat) * ((4 : Rat) / 3) := by
        rw [Rat.mul_add, Rat.mul_neg, rat_mul_div_cancel 14 3 rat_three_ne_zero,
            rat_mul_div_cancel 4 3 rat_three_ne_zero]
        rw [← Rat.intCast_ofNat (a := 3), ← Rat.intCast_ofNat (a := 6),
            ← Rat.intCast_ofNat (a := 14), ← Rat.intCast_ofNat (a := 4),
            ← Rat.intCast_mul, ← Rat.intCast_neg, ← Rat.intCast_add]
        rfl
      have hres := congrArg (fun t => (3 : Rat)⁻¹ * t) hmul
      rwa [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel 3 rat_three_ne_zero,
           Rat.one_mul, Rat.one_mul] at hres
    have h8 : (4 : Rat) * s + 4 * s = 8 * s := by
      rw [← Rat.add_mul, rat_four_add_four]
    rw [h2, h3, h4]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    calc 6 + -(8 * s) + 12 * (s * s) + -((14 : Rat) / 3)
        = (6 + -((14 : Rat) / 3)) + (-(8 * s) + 12 * (s * s)) := by
            let a1 := (6 : Rat)
            let a2 := -(8 * s)
            let a3 := 12 * (s * s)
            let a4 := -((14 : Rat) / 3)
            change a1 + a2 + a3 + a4 = (a1 + a4) + (a2 + a3)
            rw [Rat.add_assoc a1 a2 a3, Rat.add_assoc a1 (a2 + a3) a4,
                Rat.add_comm (a2 + a3) a4, ← Rat.add_assoc a1 a4 (a2 + a3)]
      _ = (4 : Rat) / 3 + (-(4 * s + 4 * s) + 12 * (s * s)) := by rw [h6, h8]
      _ = 12 * (s * s) + -(4 * s) + (-(4 * s) + (4 : Rat) / 3) := by
            rw [Rat.neg_add]
            let b1 := (4 : Rat) / 3
            let b2 := -(4 * s)
            let b3 := 12 * (s * s)
            change b1 + ((b2 + b2) + b3) = b3 + b2 + (b2 + b1)
            rw [Rat.add_comm (b2 + b2) b3, Rat.add_comm b1 (b3 + (b2 + b2)),
                Rat.add_assoc b3 (b2 + b2) b1, Rat.add_assoc b2 b2 b1, ← Rat.add_assoc b3 b2]
  apply rat_le_of_sub_nonneg
  rw [hid]
  exact Rat.mul_nonneg (Rat.le_of_lt (rat_nat_pos (by decide : 0 < 12))) (rat_sq_nonneg _)

/-- Theorem 5.2 (Threshold-matrix root positivity and second eigenvalue `>= 4`,
Misumi eq. `overviewmatrix` & L1817-1821). -/
theorem misumi_threshold_root_and_gap (a b : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hdet : a * b = 4) :
    0 < a ∧ 0 < b ∧ (4 : Rat) ≤ a + b := by
  have h04 : (0 : Rat) ≠ 4 := fun h => Rat.lt_irrefl (h ▸ rat_four_pos)
  have hane : a ≠ 0 := by intro hz; rw [hz, Rat.zero_mul] at hdet; exact h04 hdet
  have hbne : b ≠ 0 := by intro hz; rw [hz, Rat.mul_zero] at hdet; exact h04 hdet
  have htrace_sq : (4 : Rat) * 4 ≤ (a + b) * (a + b) := by
    have hid : (a + b) * (a + b) - (a - b) * (a - b) = 4 * (a * b) := by
      rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_sub_mul, rat_mul_sub, rat_mul_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [Rat.mul_comm b a]
      have h4ab : (a * b + a * b) + (a * b + a * b) = 4 * (a * b) := by
        calc (a * b + a * b) + (a * b + a * b)
            = ((1 + 1) + (1 + 1)) * (a * b) := by rw [Rat.add_mul, Rat.add_mul, Rat.one_mul]
          _ = 4 * (a * b) := by rw [rat_one_add_one, rat_two_add_two]
      rw [← h4ab]
      let u := a * a
      let v := b * b
      let w := a * b
      change (u + w + (w + v)) + (-(u) + w + (w + -(v))) = (w + w) + (w + w)
      calc (u + w + (w + v)) + (-(u) + w + (w + -(v)))
          = ((u + -(u)) + (v + -(v))) + ((w + w) + (w + w)) := by
              have hL : (u + w + (w + v)) + (-(u) + w + (w + -(v))) =
                  (u + -(u)) + ((w + w) + (w + w)) + (v + -(v)) := by
                have hA : u + w + (w + v) = u + (w + w) + v := by simp only [Rat.add_assoc]
                have hB : -(u) + w + (w + -(v)) = -(u) + (w + w) + -(v) := by simp only [Rat.add_assoc]
                rw [hA, hB]
                have hsw : ∀ x1 x2 x3 y1 y2 y3 : Rat,
                    (x1 + x2 + x3) + (y1 + y2 + y3) = (x1 + y1) + (x2 + y2) + (x3 + y3) := by
                  intro x1 x2 x3 y1 y2 y3
                  calc (x1 + x2 + x3) + (y1 + y2 + y3)
                      = x1 + (x2 + (x3 + (y1 + (y2 + y3)))) := by simp only [Rat.add_assoc]
                    _ = x1 + (y1 + (x2 + (y2 + (x3 + y3)))) := by
                          congr 1
                          rw [Rat.add_comm x3, Rat.add_assoc y1, ← Rat.add_assoc x2 y1,
                              Rat.add_comm x2 y1, Rat.add_assoc y1 x2]
                          congr 1
                          rw [Rat.add_comm (y2 + y3) x3, ← Rat.add_assoc x3 y2 y3,
                              Rat.add_comm x3 y2, Rat.add_assoc y2 x3 y3]
                    _ = (x1 + y1) + (x2 + y2) + (x3 + y3) := by simp only [Rat.add_assoc]
                exact hsw u (w + w) v (-(u)) (w + w) (-(v))
              rw [hL, Rat.add_assoc (u + -(u)), Rat.add_comm ((w + w) + (w + w)) (v + -(v)),
                  ← Rat.add_assoc]
        _ = (w + w) + (w + w) := by
              rw [Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
    have h44 : (4 : Rat) * 4 = 4 * (a * b) := by rw [hdet]
    rw [h44, ← hid]
    apply rat_le_of_sub_nonneg
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [← Rat.add_assoc ((a + b) * (a + b)), Rat.add_neg_cancel, Rat.zero_add]
    exact rat_sq_nonneg (a - b)
  have hsum_nn : 0 ≤ a + b := Rat.add_nonneg ha hb
  have hsum_ge4 : (4 : Rat) ≤ a + b := by
    cases Rat.le_total (a := 4) (b := a + b) with
    | inl hge => exact hge
    | inr hle =>
      cases rat_eq_or_lt_of_le hle with
      | inl heq => rw [heq]; exact Rat.le_refl
      | inr hlt =>
        have h1 : (a + b) * (a + b) ≤ (a + b) * 4 :=
          Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hsum_nn
        have h2 : (a + b) * 4 < 4 * 4 :=
          Rat.mul_lt_mul_of_pos_right hlt rat_four_pos
        exact False.elim (Rat.not_lt.mpr htrace_sq (rat_lt_of_le_of_lt h1 h2))
  exact ⟨Rat.lt_of_le_of_ne ha (Ne.symm hane),
         Rat.lt_of_le_of_ne hb (Ne.symm hbne),
         hsum_ge4⟩

/-- Theorem 5.3 (Antisymmetric-block positivity & same-sign gap, Misumi L1821-1823):
For ALL `0 <= s <= 1/2` (covering every `N >= 2`) and `x >= 14/3`:
(a) `6 - 4 s^2 >= 5`,
(b) `64 s^2 + 4 < (6 - 4 s^2)^2` (confirming `5 - sqrt(20) > 0`),
(c) `x - 4 s^2 >= 11/3`. -/
theorem misumi_competing_blocks_pos (s x : Rat)
    (hs0 : 0 ≤ s) (hs1 : s ≤ (1 : Rat) / 2) (hx : (14 : Rat) / 3 ≤ x) :
    5 ≤ 6 - 4 * (s * s) ∧
    64 * (s * s) + 4 < (6 - 4 * (s * s)) * (6 - 4 * (s * s)) ∧
    (11 : Rat) / 3 ≤ x - 4 * (s * s) := by
  have hhalf_nn : (0 : Rat) ≤ (1 : Rat) / 2 := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (rat_inv_pos rat_two_pos)
  have h14 : ((1 : Rat) / 2) * ((1 : Rat) / 2) = (1 : Rat) / 4 := by
    have hmul : (4 : Rat) * (((1 : Rat) / 2) * ((1 : Rat) / 2)) = (4 : Rat) * ((1 : Rat) / 4) := by
      calc (4 : Rat) * (((1 : Rat) / 2) * ((1 : Rat) / 2))
          = (2 * 2) * (((1 : Rat) / 2) * ((1 : Rat) / 2)) := by rw [rat_two_mul_two]
        _ = (2 * ((1 : Rat) / 2)) * (2 * ((1 : Rat) / 2)) := by
              rw [Rat.mul_assoc 2 2, rat_mul_left_comm 2 ((1 : Rat) / 2), ← Rat.mul_assoc]
        _ = 1 * 1 := by rw [rat_mul_div_cancel 1 2 rat_two_ne_zero]
        _ = 1 := Rat.one_mul 1
        _ = (4 : Rat) * ((1 : Rat) / 4) := (rat_mul_div_cancel 1 4 rat_four_ne_zero).symm
    have hres := congrArg (fun t => (4 : Rat)⁻¹ * t) hmul
    rw [← Rat.mul_assoc, ← Rat.mul_assoc 4⁻¹ 4 ((1 : Rat) / 4),
        Rat.inv_mul_cancel 4 rat_four_ne_zero, Rat.one_mul, Rat.one_mul] at hres
    exact hres
  have hs2 : s * s ≤ (1 : Rat) / 4 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hs1 hs0
    have h2 := Rat.mul_le_mul_of_nonneg_right hs1 hhalf_nn
    rw [h14] at h2
    exact Rat.le_trans h1 h2
  have h4s2 : 4 * (s * s) ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_left hs2 (Rat.le_of_lt rat_four_pos)
    rwa [rat_mul_div_cancel 1 4 rat_four_ne_zero] at h
  have h5 : (5 : Rat) ≤ 6 - 4 * (s * s) := by
    have h65 : (6 : Rat) + -5 = 1 := by
      rw [← Rat.intCast_ofNat (a := 6), ← Rat.intCast_ofNat (a := 5),
          ← Rat.intCast_ofNat (a := 1), ← Rat.intCast_neg, ← Rat.intCast_add]; rfl
    have hdiff : (6 - 4 * (s * s)) - 5 = 1 - 4 * (s * s) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm 6, Rat.add_assoc,
          h65, Rat.add_comm]
      rw [← Rat.sub_eq_add_neg]
    exact rat_le_of_sub_nonneg (hdiff ▸ rat_sub_nonneg_of_le h4s2)
  have hsq : 64 * (s * s) + 4 < (6 - 4 * (s * s)) * (6 - 4 * (s * s)) := by
    have hlow : (25 : Rat) ≤ (6 - 4 * (s * s)) * (6 - 4 * (s * s)) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt rat_five_pos)
      have h2 := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_trans (Rat.le_of_lt rat_five_pos) h5)
      rw [rat_five_mul_five] at h1
      exact Rat.le_trans h1 h2
    have hup : 64 * (s * s) + 4 ≤ 20 := by
      have h := Rat.mul_le_mul_of_nonneg_left hs2 (Rat.le_of_lt rat_64_pos)
      have h64 : (64 : Rat) * ((1 : Rat) / 4) = 16 := by
        have h16 : (64 : Rat) = 16 * 4 := by
          rw [← Rat.intCast_ofNat (a := 64), ← Rat.intCast_ofNat (a := 16),
              ← Rat.intCast_ofNat (a := 4), ← Rat.intCast_mul]; rfl
        rw [h16, Rat.mul_assoc, rat_mul_div_cancel 1 4 rat_four_ne_zero, Rat.mul_one]
      rw [h64] at h
      have h' := Rat.add_le_add_right (c := 4).mpr h
      rwa [rat_16_add_4] at h'
    exact rat_lt_of_le_of_lt hup (rat_lt_of_lt_of_le rat_20_lt_25 hlow)
  have h113 : (11 : Rat) / 3 ≤ x - 4 * (s * s) := by
    have hsub : (14 : Rat) / 3 + -1 = (11 : Rat) / 3 := by
      have hmul : (3 : Rat) * ((14 : Rat) / 3 + -1) = (3 : Rat) * ((11 : Rat) / 3) := by
        rw [Rat.mul_add, rat_mul_div_cancel 14 3 rat_three_ne_zero,
            rat_mul_div_cancel 11 3 rat_three_ne_zero, Rat.mul_neg, Rat.mul_one]
        rw [← Rat.intCast_ofNat (a := 14), ← Rat.intCast_ofNat (a := 3),
            ← Rat.intCast_ofNat (a := 11), ← Rat.intCast_neg, ← Rat.intCast_add]; rfl
      have := congrArg (fun t => (3 : Rat)⁻¹ * t) hmul
      rwa [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel 3 rat_three_ne_zero,
           Rat.one_mul, Rat.one_mul] at this
    rw [Rat.sub_eq_add_neg, ← hsub]
    have hneg : (-1 : Rat) ≤ -(4 * (s * s)) := by
      have h := Rat.add_le_add_right (c := -1 + -(4 * (s * s))).mpr h4s2
      rw [← Rat.add_assoc (4 * (s * s)), Rat.add_comm (4 * (s * s)) (-1),
          Rat.add_assoc (-1), Rat.add_neg_cancel, Rat.add_zero] at h
      rw [← Rat.add_assoc 1, Rat.add_neg_cancel, Rat.zero_add] at h
      exact h
    exact rat_add_le_add hx hneg
  exact ⟨h5, hsq, h113⟩

/-! ## Section 6: 3D Anisotropic Box-Chain Counting & Tail Bounds (arXiv:2611.39042) -/

/-- Exact anchor multiplicity bound in Shen `lem:count-A-chain` (L1242-1244):
`3 * (2t + 1)^3 <= 81^t` for all `t >= 1` (tight equality `81 = 81` at `t = 1`). -/
theorem shen_anchor_bound : ∀ t : Nat, 1 ≤ t → 3 * (2 * t + 1) ^ 3 ≤ 81 ^ t := by
  intro t ht
  induction t with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hprev : 3 * (2 * (m + 1) + 1) ^ 3 ≤ 81 ^ (m + 1) :=
        ih (Nat.succ_le_succ (Nat.zero_le m))
      have hstep : (2 * (m + 2) + 1) ^ 3 ≤ 81 * (2 * (m + 1) + 1) ^ 3 := by
        have hlin : 2 * (m + 2) + 1 ≤ 3 * (2 * (m + 1) + 1) := by omega
        have hcube : (2 * (m + 2) + 1) ^ 3 ≤ (3 * (2 * (m + 1) + 1)) ^ 3 :=
          Nat.pow_le_pow_left hlin 3
        have hrhs : (3 * (2 * (m + 1) + 1)) ^ 3 = 27 * (2 * (m + 1) + 1) ^ 3 := by
          rw [Nat.mul_pow]
        exact Nat.le_trans (hrhs ▸ hcube) (Nat.mul_le_mul_right _ (by decide))
      calc 3 * (2 * (m + 2) + 1) ^ 3
          ≤ 3 * (81 * (2 * (m + 1) + 1) ^ 3) := Nat.mul_le_mul_left 3 hstep
        _ = 81 * (3 * (2 * (m + 1) + 1) ^ 3) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 3 81, Nat.mul_assoc]
        _ ≤ 81 * 81 ^ (m + 1) := Nat.mul_le_mul_left 81 hprev
        _ = 81 ^ (m + 2) := by
            have hpow : 81 * 81 ^ (m + 1) = 81 ^ (m + 1) * 81 := Nat.mul_comm _ _
            rw [hpow]
            exact (Nat.pow_succ 81 (m + 1)).symm

def sumNat : List Nat → Nat
  | [] => 0
  | s :: rest => s + sumNat rest

def prodTree48 : List Nat → Nat
  | [] => 1
  | s :: rest => 48 ^ (2 * (s - 1)) * prodTree48 rest

def prodAdj81 : List Nat → Nat
  | [] => 1
  | [_] => 1
  | s1 :: s2 :: rest => 81 ^ (s1 + s2) * prodAdj81 (s2 :: rest)

def shenD0 : Nat := 2 * 48 ^ 2 * 81 ^ 2

theorem shenD0_val : shenD0 = 30233088 := by decide

private theorem prodTree48_le (sizes : List Nat) :
    prodTree48 sizes ≤ (48 ^ 2) ^ sumNat sizes := by
  induction sizes with
  | nil => simp [prodTree48, sumNat]
  | cons s rest ih =>
    simp only [prodTree48, sumNat]
    have h1 : 48 ^ (2 * (s - 1)) ≤ (48 ^ 2) ^ s := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide : 0 < 48) (by omega)
    calc 48 ^ (2 * (s - 1)) * prodTree48 rest
        ≤ (48 ^ 2) ^ s * (48 ^ 2) ^ sumNat rest := Nat.mul_le_mul h1 ih
      _ = (48 ^ 2) ^ (s + sumNat rest) := by rw [Nat.pow_add]

private theorem prodAdj81_direct (hd : Nat) (tl : List Nat) :
    prodAdj81 (hd :: tl) ≤ 81 ^ (hd + 2 * sumNat tl) := by
  induction tl generalizing hd with
  | nil =>
    simp only [prodAdj81, sumNat, Nat.mul_zero, Nat.add_zero]
    exact Nat.one_le_pow _ _ (by decide)
  | cons nxt t2 ih =>
    simp only [prodAdj81, sumNat]
    calc 81 ^ (hd + nxt) * prodAdj81 (nxt :: t2)
        ≤ 81 ^ (hd + nxt) * 81 ^ (nxt + 2 * sumNat t2) := Nat.mul_le_mul_left _ (ih nxt)
      _ = 81 ^ ((hd + nxt) + (nxt + 2 * sumNat t2)) := by rw [← Nat.pow_add]
      _ = 81 ^ (hd + 2 * (nxt + sumNat t2)) := by
            have he : (hd + nxt) + (nxt + 2 * sumNat t2) = hd + 2 * (nxt + sumNat t2) := by omega
            rw [he]

private theorem prodAdj81_le (sizes : List Nat) :
    prodAdj81 sizes ≤ (81 ^ 2) ^ sumNat sizes := by
  cases sizes with
  | nil => simp [prodAdj81, sumNat]
  | cons s1 tl =>
    simp only [sumNat]
    calc prodAdj81 (s1 :: tl)
        ≤ 81 ^ (s1 + 2 * sumNat tl) := prodAdj81_direct s1 tl
      _ ≤ 81 ^ (2 * (s1 + sumNat tl)) :=
          Nat.pow_le_pow_right (by decide : 0 < 81) (by omega)
      _ = (81 ^ 2) ^ (s1 + sumNat tl) := by rw [Nat.pow_mul]

/-- Theorem 6.1 (Shen `lem:count-A-chain`, L1226-1256):
For ANY list of component sizes `sizes` with `sumNat sizes = n`,
`2^(n - 1) * prodTree48 sizes * prodAdj81 sizes <= D_0^n`,
where `D_0 = 2 * 48^2 * 81^2 = 30,233,088`. -/
theorem shen_chain_count_bound (sizes : List Nat) :
    2 ^ (sumNat sizes - 1) * prodTree48 sizes * prodAdj81 sizes ≤
      shenD0 ^ sumNat sizes := by
  let n := sumNat sizes
  have h2 : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n 1)
  have h48 : prodTree48 sizes ≤ (48 ^ 2) ^ n := prodTree48_le sizes
  have h81 : prodAdj81 sizes ≤ (81 ^ 2) ^ n := prodAdj81_le sizes
  calc 2 ^ (n - 1) * prodTree48 sizes * prodAdj81 sizes
      ≤ 2 ^ n * (48 ^ 2) ^ n * (81 ^ 2) ^ n :=
          Nat.mul_le_mul (Nat.mul_le_mul h2 h48) h81
    _ = (2 * 48 ^ 2 * 81 ^ 2) ^ n := by rw [Nat.mul_pow, Nat.mul_pow]
    _ = shenD0 ^ n := rfl

/-- Exact rational geometric sum bound for Shen `eq:e:geo-sum` (L1273-1275):
for any `M : Nat`, `sum_{j=0}^{M} (1/2)^j <= 2`. -/
def geomHalfSum : Nat → Rat
  | 0 => 1
  | M + 1 => 1 + ((1 : Rat) / 2) * geomHalfSum M

theorem geomHalfSum_closed (M : Nat) :
    geomHalfSum M ≤ 2 := by
  have hhalf_nn : (0 : Rat) ≤ (1 : Rat) / 2 := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (rat_inv_pos rat_two_pos)
  induction M with
  | zero =>
    simp only [geomHalfSum]
    change Rat.blt 2 1 = false
    unfold Rat.blt; decide
  | succ k ih =>
    simp only [geomHalfSum]
    have hmul : ((1 : Rat) / 2) * geomHalfSum k ≤ ((1 : Rat) / 2) * 2 :=
      Rat.mul_le_mul_of_nonneg_left ih hhalf_nn
    rw [rat_div_mul_cancel 1 2 rat_two_ne_zero] at hmul
    have hsum := Rat.add_le_add_left (c := 1).mpr hmul
    rwa [rat_one_add_one] at hsum

/-- Theorem 6.2 (Shen `eq:e:geo-sum` tail bound, L1269-1276):
At `q_* = 1 / (2 * D_0)`, for ANY `D0, N0, M : Nat`,
`2 * (1/q_*)^2 * (1/2)^N0 * sum_{j=0}^{M} (1/2)^j <= 4 * (2 * D_0)^2 * (1/2)^N0`,
giving the exact `m = (1/2) log 2` exponential decay prefactor `4 * q_*^{-2}`. -/
theorem shen_geom_tail_bound (D0 : Nat) (N0 M : Nat) :
    let qinv : Rat := 2 * (D0 : Rat)
    let decay : Rat := ((1 : Rat) / 2) ^ N0
    2 * (qinv * qinv) * decay * geomHalfSum M ≤ 4 * (qinv * qinv) * decay := by
  intro qinv decay
  have hhalf_nn : (0 : Rat) ≤ (1 : Rat) / 2 := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (rat_inv_pos rat_two_pos)
  have hdecay_nn : 0 ≤ decay := by
    show 0 ≤ ((1 : Rat) / 2) ^ N0
    induction N0 with
    | zero =>
      rw [Rat.pow_zero]
      exact Rat.le_of_lt rat_one_pos
    | succ k ih =>
      rw [Rat.pow_succ]
      exact Rat.mul_nonneg ih hhalf_nn
  have hcoef_nn : 0 ≤ 2 * (qinv * qinv) * decay :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt rat_two_pos) (rat_sq_nonneg qinv)) hdecay_nn
  have hstep := Rat.mul_le_mul_of_nonneg_left (geomHalfSum_closed M) hcoef_nn
  calc 2 * (qinv * qinv) * decay * geomHalfSum M
      ≤ 2 * (qinv * qinv) * decay * 2 := hstep
    _ = 4 * (qinv * qinv) * decay := by
          rw [Rat.mul_comm (2 * (qinv * qinv) * decay) 2, ← Rat.mul_assoc,
              ← Rat.mul_assoc, rat_two_mul_two]

/-! ## Section 7: Non-Vacuity / Inhabitation Witnesses for Abstract Algebras -/

/-- `Int` with identity involution satisfies every axiom of `StarRing`. -/
def intStarRing : StarRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  star := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  neg_zero := Int.neg_zero
  neg_add := fun a b => by omega
  neg_neg := Int.neg_neg
  mul_assoc := Int.mul_assoc
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  mul_zero := Int.mul_zero
  mul_neg := Int.mul_neg
  neg_mul := Int.neg_mul
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  star_add := fun _ _ => rfl
  star_neg := fun _ => rfl
  star_mul := fun a b => Int.mul_comm a b

/-- `Mat2 Int` with transpose involution is a genuinely noncommutative `StarRing`. -/
def mat2IntStarRing : StarRing (Mat2 Int) where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 1⟩
  add M N := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩
  neg M := ⟨-M.a, -M.b, -M.c, -M.d⟩
  mul M N := Mat2.mul intStarRing M N
  star M := ⟨M.a, M.c, M.b, M.d⟩
  add_assoc := by
    intro x y z; cases x; cases y; cases z
    simp only [Mat2.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩
  add_comm := by
    intro x y; cases x; cases y
    simp only [Mat2.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩
  zero_add := by intro x; cases x; simp only [Int.zero_add]
  add_zero := by intro x; cases x; simp only [Int.add_zero]
  add_neg := by
    intro x; cases x; simp only [Mat2.mk.injEq]
    exact ⟨Int.add_right_neg _, Int.add_right_neg _, Int.add_right_neg _, Int.add_right_neg _⟩
  neg_zero := rfl
  neg_add := by
    intro x y; cases x; cases y; simp only [Mat2.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  neg_neg := by
    intro x; cases x; simp only [Int.neg_neg]
  mul_assoc := by
    rintro ⟨xa, xb, xc, xd⟩ ⟨ya, yb, yc, yd⟩ ⟨za, zb, zc, zd⟩
    simp only [Mat2.mul, intStarRing, Mat2.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc]
    exact ⟨by omega, by omega, by omega, by omega⟩
  mul_add := by
    intro x y z; cases x; cases y; cases z
    simp only [Mat2.mul, intStarRing, Mat2.mk.injEq, Int.mul_add]
    exact ⟨by omega, by omega, by omega, by omega⟩
  add_mul := by
    intro x y z; cases x; cases y; cases z
    simp only [Mat2.mul, intStarRing, Mat2.mk.injEq, Int.add_mul]
    exact ⟨by omega, by omega, by omega, by omega⟩
  mul_zero := by
    intro x; cases x
    simp only [Mat2.mul, intStarRing, Int.mul_zero, Int.add_zero]
  mul_neg := by
    intro x y; cases x; cases y
    simp only [Mat2.mul, intStarRing, Mat2.mk.injEq, Int.mul_neg]
    exact ⟨by omega, by omega, by omega, by omega⟩
  neg_mul := by
    intro x y; cases x; cases y
    simp only [Mat2.mul, intStarRing, Mat2.mk.injEq, Int.neg_mul]
    exact ⟨by omega, by omega, by omega, by omega⟩
  one_mul := by
    intro x; cases x
    simp only [Mat2.mul, intStarRing, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  mul_one := by
    intro x; cases x
    simp only [Mat2.mul, intStarRing, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  star_add := fun _ _ => rfl
  star_neg := fun _ => rfl
  star_mul := by
    rintro ⟨xa, xb, xc, xd⟩ ⟨ya, yb, yc, yd⟩
    simp only [Mat2.mul, intStarRing, Mat2.mk.injEq]
    exact ⟨by rw [Int.mul_comm xa ya, Int.mul_comm xb yc],
           by rw [Int.mul_comm xc ya, Int.mul_comm xd yc],
           by rw [Int.mul_comm xa yb, Int.mul_comm xb yd],
           by rw [Int.mul_comm xc yb, Int.mul_comm xd yd]⟩

/-- Theorem 7.1 (`StarRing` is inhabited by a noncommutative ring, `Mat2 Int`). -/
theorem starRing_noncomm_inhabited :
    ∃ M1 M2 : Mat2 Int,
      mat2IntStarRing.mul M1 M2 ≠ mat2IntStarRing.mul M2 M1 := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩
  intro heq
  have h := congrArg Mat2.a heq
  simp [mat2IntStarRing, Mat2.mul, intStarRing] at h

/-- Linear operator on lattice electric-flux wavefunctions `psi : (Nat -> Int) -> Int`. -/
structure LatticeOp where
  fn : ((Nat → Int) → Int) → ((Nat → Int) → Int)
  map_sub : ∀ f g v, fn (fun w => f w - g w) v = fn f v - fn g v
  map_zsmul : ∀ n f v, fn (fun w => n * f w) v = n * fn f v

private theorem latticeOp_ext {F G : LatticeOp} (h : ∀ f v, F.fn f v = G.fn f v) :
    F = G := by
  cases F; cases G
  have hfn : _ = _ := funext fun f => funext fun v => h f v
  subst hfn; rfl

/-- Faithful infinite-dimensional Kogut-Susskind lattice representation of `U1Alg`
for ALL links `l : Nat` simultaneously (`E_l psi v = v l * psi v`,
`U_l psi v = psi (v - e_l)`, `U_l^dag psi v = psi (v + e_l)`). -/
def fockU1Alg : U1Alg LatticeOp where
  zero :=
    { fn := fun _ _ => 0
      map_sub := fun _ _ _ => by omega
      map_zsmul := fun _ _ _ => by simp }
  one :=
    { fn := id
      map_sub := fun _ _ _ => rfl
      map_zsmul := fun _ _ _ => rfl }
  add F G :=
    { fn := fun f v => F.fn f v + G.fn f v
      map_sub := fun f g v => by rw [F.map_sub, G.map_sub]; omega
      map_zsmul := fun n f v => by rw [F.map_zsmul, G.map_zsmul, Int.mul_add] }
  sub F G :=
    { fn := fun f v => F.fn f v - G.fn f v
      map_sub := fun f g v => by rw [F.map_sub, G.map_sub]; omega
      map_zsmul := fun n f v => by rw [F.map_zsmul, G.map_zsmul, Int.mul_sub] }
  mul F G :=
    { fn := fun f => F.fn (G.fn f)
      map_sub := fun f g v => by
        have h : G.fn (fun w => f w - g w) = fun w => G.fn f w - G.fn g w :=
          funext (G.map_sub f g)
        rw [h, F.map_sub]
      map_zsmul := fun n f v => by
        have h : G.fn (fun w => n * f w) = fun w => n * G.fn f w :=
          funext (G.map_zsmul n f)
        rw [h, F.map_zsmul] }
  zsmul n F :=
    { fn := fun f v => n * F.fn f v
      map_sub := fun f g v => by rw [F.map_sub, Int.mul_sub]
      map_zsmul := fun m f v => by
        rw [F.map_zsmul, ← Int.mul_assoc, Int.mul_comm n m, Int.mul_assoc] }
  E l :=
    { fn := fun f v => v l * f v
      map_sub := fun f g v => Int.mul_sub _ _ _
      map_zsmul := fun n f v => by
        rw [← Int.mul_assoc, Int.mul_comm (v l) n, Int.mul_assoc] }
  U b l' :=
    { fn := fun f v => f (fun k => if k = l' then (if b then v k - 1 else v k + 1) else v k)
      map_sub := fun _ _ _ => rfl
      map_zsmul := fun _ _ _ => rfl }
  mul_assoc := fun _ _ _ => latticeOp_ext fun _ _ => rfl
  one_mul := fun _ => latticeOp_ext fun _ _ => rfl
  mul_one := fun _ => latticeOp_ext fun _ _ => rfl
  mul_sub := fun F G H => latticeOp_ext fun f v => by
    change F.fn (fun w => G.fn f w - H.fn f w) v = F.fn (G.fn f) v - F.fn (H.fn f) v
    exact F.map_sub (G.fn f) (H.fn f) v
  sub_mul := fun _ _ _ => latticeOp_ext fun _ _ => rfl
  mul_zsmul := fun n F G => latticeOp_ext fun f v => by
    change F.fn (fun w => n * G.fn f w) v = n * F.fn (G.fn f) v
    exact F.map_zsmul n (G.fn f) v
  zsmul_mul := fun _ _ _ => latticeOp_ext fun _ _ => rfl
  zsmul_zero := fun _ => latticeOp_ext fun _ _ => by simp
  zsmul_add := fun n m F => latticeOp_ext fun f v => Int.add_mul n m (F.fn f v)
  sub_self := fun _ => latticeOp_ext fun _ _ => by dsimp; omega
  sub_split := fun _ _ _ => latticeOp_ext fun _ _ => by dsimp; omega
  comm_E_U := fun l b l' => latticeOp_ext fun f v => by
    change v l * f (fun k => if k = l' then (if b then v k - 1 else v k + 1) else v k) -
      (if l = l' then (if b then v l - 1 else v l + 1) else v l) *
        f (fun k => if k = l' then (if b then v k - 1 else v k + 1) else v k) =
      (if l' = l then (if b then (1 : Int) else -1) else 0) *
        f (fun k => if k = l' then (if b then v k - 1 else v k + 1) else v k)
    rw [← Int.sub_mul]
    congr 1
    by_cases hll : l = l'
    · subst hll; cases b <;> simp <;> omega
    · have hll' : l' ≠ l := fun h => hll h.symm
      simp [hll, hll']
  comm_E_E := fun l l' => latticeOp_ext fun f v => by
    change v l * (v l' * f v) = v l' * (v l * f v)
    rw [← Int.mul_assoc, Int.mul_comm (v l) (v l'), Int.mul_assoc]
  comm_U_U := fun b1 l1 b2 l2 => latticeOp_ext fun f v => by
    change f _ = f _
    congr 1
    funext k
    by_cases h1 : k = l1 <;> by_cases h2 : k = l2 <;> cases b1 <;> cases b2 <;>
      simp [h1, h2] <;> omega

/-- Theorem 7.2 (`U1Alg` is inhabited by a nontrivial Kogut-Susskind lattice algebra
where `[E_0, U_0] = U_0 != 0`). -/
theorem u1Alg_fock_nontrivial :
    fockU1Alg.sub (fockU1Alg.mul (fockU1Alg.E 0) (fockU1Alg.U true 0))
                  (fockU1Alg.mul (fockU1Alg.U true 0) (fockU1Alg.E 0)) ≠
      fockU1Alg.zero := by
  intro heq
  have h := congrArg (fun op : LatticeOp => op.fn (fun _ => 1) (fun _ => 0)) heq
  have h1 : (0 : Int) * 1 - (0 - 1) * 1 = 0 := h
  omega

end YMBootstrapGapObstruction

/-! ## Axiom Audit (checked independently via `lean -DautoImplicit=false`) -/
#print axioms YMBootstrapGapObstruction.linGapQuad_nonneg_of_gap
#print axioms YMBootstrapGapObstruction.linGap_upper_bound_witness
#print axioms YMBootstrapGapObstruction.mDelta_pd_does_not_imply_mG_psd
#print axioms YMBootstrapGapObstruction.bootstrap_gap_closing_blindness
#print axioms YMBootstrapGapObstruction.mDelta_pure_light_mode_detects
#print axioms YMBootstrapGapObstruction.su2_adj_sum
#print axioms YMBootstrapGapObstruction.su2_adj_trace_product
#print axioms YMBootstrapGapObstruction.su2_adj_mul_noncomm
#print axioms YMBootstrapGapObstruction.su2_single_trace_doubling
#print axioms YMBootstrapGapObstruction.u1_single_e_comm
#print axioms YMBootstrapGapObstruction.u1_single_e_reduction
#print axioms YMBootstrapGapObstruction.u1_multi_e_shift_k1
#print axioms YMBootstrapGapObstruction.u1_multi_e_shift_step
#print axioms YMBootstrapGapObstruction.schur_gap_iff
#print axioms YMBootstrapGapObstruction.schur_gap_fails_low_gamma
#print axioms YMBootstrapGapObstruction.feshbach_matching_gap_pos
#print axioms YMBootstrapGapObstruction.misumi_light_diag_min
#print axioms YMBootstrapGapObstruction.misumi_threshold_root_and_gap
#print axioms YMBootstrapGapObstruction.misumi_competing_blocks_pos
#print axioms YMBootstrapGapObstruction.shen_anchor_bound
#print axioms YMBootstrapGapObstruction.shen_chain_count_bound
#print axioms YMBootstrapGapObstruction.shen_geom_tail_bound
#print axioms YMBootstrapGapObstruction.starRing_noncomm_inhabited
#print axioms YMBootstrapGapObstruction.u1Alg_fock_nontrivial
