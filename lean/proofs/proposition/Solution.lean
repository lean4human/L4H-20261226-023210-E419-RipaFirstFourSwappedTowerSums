import Target
import Mathlib.Data.Nat.Hyperoperation
import Mathlib.Tactic.NormNum

lemma hyper4_zero (x : ℕ) : hyperoperation 4 x 0 = 1 := hyperoperation_ge_three_eq_one 1 x

lemma hyper4_succ (x k : ℕ) : hyperoperation 4 x (k + 1) = x ^ hyperoperation 4 x k := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, hyperoperation_recursion, hyperoperation_three]

lemma hyper4_one (x : ℕ) : hyperoperation 4 x 1 = x := by
  rw [hyper4_succ, hyper4_zero, pow_one]

lemma hyper4_two (x : ℕ) : hyperoperation 4 x 2 = x ^ x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, hyper4_succ, hyper4_one]

lemma hyper4_pos (x : ℕ) (hx : 2 ≤ x) (k : ℕ) : 1 ≤ hyperoperation 4 x k := by
  cases k with
  | zero => rw [hyper4_zero]
  | succ k =>
    rw [hyper4_succ]
    exact Nat.one_le_pow _ _ (by omega)

lemma hyper4_ge_base (x : ℕ) (hx : 2 ≤ x) (k : ℕ) (hk : 1 ≤ k) : x ≤ hyperoperation 4 x k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [hyper4_succ]
  have hpos : 1 ≤ hyperoperation 4 x j := hyper4_pos x hx j
  calc x = x ^ 1 := (pow_one x).symm
    _ ≤ x ^ hyperoperation 4 x j := Nat.pow_le_pow_right (by omega) hpos

lemma hyper4_mono_height (x : ℕ) (hx : 2 ≤ x) {a b : ℕ} (h : a ≤ b) :
    hyperoperation 4 x a ≤ hyperoperation 4 x b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with hEq | hLt
    · subst hEq; exact le_rfl
    · have hab : a ≤ b := by omega
      have h1 : hyperoperation 4 x a ≤ hyperoperation 4 x b := ih hab
      have h2 : hyperoperation 4 x b ≤ hyperoperation 4 x (b + 1) := by
        rw [hyper4_succ]
        by_cases hb : b = 0
        · subst hb
          rw [hyper4_zero, pow_one]
          omega
        · have hb1 : 1 ≤ b := by omega
          have hxle : x ≤ hyperoperation 4 x b := hyper4_ge_base x hx b hb1
          have hpow : hyperoperation 4 x b < 2 ^ hyperoperation 4 x b := Nat.lt_two_pow_self
          have hbase : 2 ^ hyperoperation 4 x b ≤ x ^ hyperoperation 4 x b :=
            Nat.pow_le_pow_left hx _
          omega
      exact le_trans h1 h2

lemma hyper4_mono_base {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    hyperoperation 4 x k ≤ hyperoperation 4 y k := by
  induction k with
  | zero => rw [hyper4_zero, hyper4_zero]
  | succ k ih =>
    rw [hyper4_succ, hyper4_succ]
    calc x ^ hyperoperation 4 x k
        ≤ y ^ hyperoperation 4 x k := Nat.pow_le_pow_left hxy _
      _ ≤ y ^ hyperoperation 4 y k := Nat.pow_le_pow_right (by omega) ih

lemma two_pow_fifty_gt : 15251194969974 < 2 ^ 50 := by norm_num

lemma big_of_exp {a e : ℕ} (ha : 2 ≤ a) (he : 50 ≤ e) : 15251194969974 < a ^ e := by
  have h1 : 2 ^ 50 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have h2 : 2 ^ e ≤ a ^ e := Nat.pow_le_pow_left ha _
  have h3 : 15251194969974 < 2 ^ 50 := two_pow_fifty_gt
  omega

lemma hyper4_three (x : ℕ) : hyperoperation 4 x 3 = x ^ (x ^ x) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, hyper4_succ, hyper4_two]

lemma sum_gt_of_left {x y : ℕ} (h : 15251194969974 < hyperoperation 4 x y) :
    15251194969974 < interchangedTowerSum x y := by
  unfold interchangedTowerSum
  omega

lemma val_22 : interchangedTowerSum 2 2 = 8 := by
  unfold interchangedTowerSum
  rw [hyper4_two]
  norm_num

lemma val_23 : interchangedTowerSum 2 3 = 43 := by
  unfold interchangedTowerSum
  rw [hyper4_three, hyper4_two]
  norm_num

lemma val_32 : interchangedTowerSum 3 2 = 43 := by
  unfold interchangedTowerSum
  rw [hyper4_two, hyper4_three]
  norm_num

lemma val_24 : interchangedTowerSum 2 4 = 65792 := by
  unfold interchangedTowerSum
  have h24 : hyperoperation 4 2 4 = 65536 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, hyper4_succ, hyper4_three]
    norm_num
  have h42 : hyperoperation 4 4 2 = 256 := by
    rw [hyper4_two]
    norm_num
  rw [h24, h42]

lemma val_42 : interchangedTowerSum 4 2 = 65792 := by
  unfold interchangedTowerSum
  have h24 : hyperoperation 4 2 4 = 65536 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, hyper4_succ, hyper4_three]
    norm_num
  have h42 : hyperoperation 4 4 2 = 256 := by
    rw [hyper4_two]
    norm_num
  rw [h42, h24]

lemma val_33 : interchangedTowerSum 3 3 = 15251194969974 := by
  unfold interchangedTowerSum
  rw [hyper4_three]
  norm_num

lemma hyper25_gt : 15251194969974 < hyperoperation 4 2 5 := by
  have h : hyperoperation 4 2 5 = 2 ^ hyperoperation 4 2 4 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, hyper4_succ]
  have h4 : hyperoperation 4 2 4 = 65536 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, hyper4_succ, hyper4_three]
    norm_num
  rw [h, h4]
  exact big_of_exp (by norm_num) (by norm_num)

lemma case_left_two (y : ℕ) (hy : 2 ≤ y)
    (hle : interchangedTowerSum 2 y ≤ 15251194969974) :
    interchangedTowerSum 2 y = 8 ∨ interchangedTowerSum 2 y = 43 ∨
      interchangedTowerSum 2 y = 65792 ∨ interchangedTowerSum 2 y = 15251194969974 := by
  by_cases h5 : 5 ≤ y
  · have hmono : hyperoperation 4 2 5 ≤ hyperoperation 4 2 y :=
      hyper4_mono_height 2 (by norm_num) h5
    have hbig : 15251194969974 < hyperoperation 4 2 5 := hyper25_gt
    have : 15251194969974 < interchangedTowerSum 2 y := by
      unfold interchangedTowerSum
      omega
    omega
  · have : y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases this with rfl | rfl | rfl
    · left; exact val_22
    · right; left; exact val_23
    · right; right; left; exact val_24

lemma case_right_two (x : ℕ) (hx : 2 ≤ x)
    (hle : interchangedTowerSum x 2 ≤ 15251194969974) :
    interchangedTowerSum x 2 = 8 ∨ interchangedTowerSum x 2 = 43 ∨
      interchangedTowerSum x 2 = 65792 ∨ interchangedTowerSum x 2 = 15251194969974 := by
  have hswap : interchangedTowerSum x 2 = interchangedTowerSum 2 x := by
    unfold interchangedTowerSum
    omega
  rw [hswap] at hle ⊢
  exact case_left_two x hx hle

lemma case_both_ge_three (x y : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y)
    (hle : interchangedTowerSum x y ≤ 15251194969974) :
    interchangedTowerSum x y = 8 ∨ interchangedTowerSum x y = 43 ∨
      interchangedTowerSum x y = 65792 ∨ interchangedTowerSum x y = 15251194969974 := by
  by_cases hboth : x = 3 ∧ y = 3
  · rcases hboth with ⟨rfl, rfl⟩
    right; right; right; exact val_33
  · have hbig : 15251194969974 < interchangedTowerSum x y := by
      by_cases hy4 : 4 ≤ y
      · -- x ≥ 3, y ≥ 4
        have h3 : hyperoperation 4 x 3 = x ^ (x ^ x) := hyper4_three x
        have hxx : 27 ≤ x ^ x := by
          have : 3 ^ 3 ≤ x ^ x := by
            calc 3 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx _
              _ ≤ x ^ x := Nat.pow_le_pow_right (by omega) hx
          norm_num at this
          exact this
        have hcube : 3 ^ 27 ≤ x ^ (x ^ x) := by
          calc 3 ^ 27 ≤ x ^ 27 := Nat.pow_le_pow_left hx _
            _ ≤ x ^ (x ^ x) := Nat.pow_le_pow_right (by omega) hxx
        have h27 : 50 ≤ 3 ^ 27 := by norm_num
        have hexp : 50 ≤ hyperoperation 4 x 3 := by
          rw [h3]
          omega
        have h4 : hyperoperation 4 x 4 = x ^ hyperoperation 4 x 3 := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, hyper4_succ]
        have hbig4 : 15251194969974 < hyperoperation 4 x 4 := by
          rw [h4]
          exact big_of_exp (by omega) hexp
        have hmono : hyperoperation 4 x 4 ≤ hyperoperation 4 x y :=
          hyper4_mono_height x (by omega) hy4
        unfold interchangedTowerSum
        omega
      · -- y = 3 and x ≥ 4
        have hy3 : y = 3 := by omega
        have hx4 : 4 ≤ x := by omega
        subst hy3
        have h3 : hyperoperation 4 x 3 = x ^ (x ^ x) := hyper4_three x
        have hxx : 256 ≤ x ^ x := by
          have : 4 ^ 4 ≤ x ^ x := by
            calc 4 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx4 _
              _ ≤ x ^ x := Nat.pow_le_pow_right (by omega) hx4
          norm_num at this
          exact this
        have hpow : 4 ^ 256 ≤ x ^ (x ^ x) := by
          calc 4 ^ 256 ≤ x ^ 256 := Nat.pow_le_pow_left hx4 _
            _ ≤ x ^ (x ^ x) := Nat.pow_le_pow_right (by omega) hxx
        have : 15251194969974 < hyperoperation 4 x 3 := by
          rw [h3]
          have : 15251194969974 < 4 ^ 256 := big_of_exp (by norm_num) (by norm_num)
          omega
        unfold interchangedTowerSum
        omega
    omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  constructor
  · intro hsum
    rcases hsum with ⟨x, y, hx, hy, hxy⟩
    have hle : interchangedTowerSum x y ≤ 15251194969974 := by
      rw [hxy]; exact hn
    have hclass :
        interchangedTowerSum x y = 8 ∨ interchangedTowerSum x y = 43 ∨
          interchangedTowerSum x y = 65792 ∨ interchangedTowerSum x y = 15251194969974 := by
      by_cases hx2 : x = 2
      · subst hx2
        exact case_left_two y hy hle
      · by_cases hy2 : y = 2
        · subst hy2
          exact case_right_two x hx hle
        · have hx3 : 3 ≤ x := by omega
          have hy3 : 3 ≤ y := by omega
          exact case_both_ge_three x y hx3 hy3 hle
    rw [hxy] at hclass
    exact hclass
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨2, 2, by norm_num, by norm_num, val_22⟩
    · exact ⟨2, 3, by norm_num, by norm_num, val_23⟩
    · exact ⟨2, 4, by norm_num, by norm_num, val_24⟩
    · exact ⟨3, 3, by norm_num, by norm_num, val_33⟩
