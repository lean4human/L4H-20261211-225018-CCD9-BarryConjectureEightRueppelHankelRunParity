import Mathlib
import Target

/-!
Barry's Conjecture 8 on Rueppel Hankel determinants and binary runs (OEIS A268411).

Proof outline:
1. For r(x) = sum_{j >= 0} x^(2^j - 1), g(x) = 1 + x * r(x), and f(x) = g(x)^(-1),
   left-multiplying the (n+1) x (n+1) Hankel matrix H(f) by the unit lower-triangular
   Toeplitz matrix L(g) clears column 0 below the top entry 1 and turns the remaining
   n x n block into (-G_2) * U(f), where G_2 = (g_{i+j+2}) = (r_{i+j+1}) = mHMat n
   and U(f) is unit upper-triangular. Hence det H(f) = (-1)^n * Hdet n.
2. Block-splitting the Rueppel Hankel matrices M_h and M_H into even and odd indices
   gives hdet m = (-1)^(m / 2) and (-1)^(m - 1) * hdet m * Hdet m = -(-1)^(runCount m)
   for all m >= 1.
3. Combining (1), (2), and (-1)^(n.choose 2) = (-1)^(n / 2) yields
   h_n = (-1)^(n.choose 2) * (-1)^(runCount n) for all n, so
   |(-1)^(n.choose 2) - h_n| = 2 * (runCount n % 2).
-/

private def rueppelFn (k : ℕ) : ℤ :=
  if k + 1 = 2 ^ Nat.log2 (k + 1) then 1 else 0

private def mhMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val)

private def mHMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val + 1)

private def hdet (m : ℕ) : ℤ := (mhMat m).det

private def Hdet (m : ℕ) : ℤ := (mHMat m).det

private def runCount (m : ℕ) : ℕ :=
  Finset.sum (Finset.range m) fun j =>
    if (m / 2 ^ j) % 2 = 1 ∧ (m / 2 ^ (j + 1)) % 2 = 0 then 1 else 0

private lemma rueppelFn_zero : rueppelFn 0 = 1 := by
  decide

private lemma log2_two_mul {a : ℕ} (ha : a ≠ 0) : Nat.log2 (2 * a) = Nat.log2 a + 1 := by
  rw [Nat.log2_eq_iff (by omega)]
  have h1 := Nat.log2_self_le ha
  have h2 := Nat.lt_log2_self (n := a)
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ, pow_succ]; omega

private lemma rueppelFn_two_mul_add_one (t : ℕ) : rueppelFn (2 * t + 1) = rueppelFn t := by
  unfold rueppelFn
  have h1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
  rw [h1, log2_two_mul (by omega), pow_succ']
  have hiff : 2 * (t + 1) = 2 * 2 ^ Nat.log2 (t + 1) ↔ t + 1 = 2 ^ Nat.log2 (t + 1) := by omega
  simp [hiff]

private lemma rueppelFn_two_mul_add_two (t : ℕ) : rueppelFn (2 * t + 2) = 0 := by
  unfold rueppelFn
  have hne : 2 * t + 2 + 1 ≠ 2 ^ Nat.log2 (2 * t + 2 + 1) := by
    intro heq
    have hge : 1 ≤ Nat.log2 (2 * t + 2 + 1) := by
      rw [Nat.le_log2 (by omega)]
      omega
    have heven : 2 ∣ 2 ^ Nat.log2 (2 * t + 2 + 1) := dvd_pow_self 2 (by omega)
    rw [← heq] at heven
    omega
  simp [hne]

private def swapPrefix (k : ℕ) : ℕ → Equiv.Perm (Fin k ⊕ Fin k)
  | 0 => 1
  | j + 1 =>
    if h : j < k then
      Equiv.swap (Sum.inl ⟨j, h⟩) (Sum.inr ⟨j, h⟩) * swapPrefix k j
    else
      swapPrefix k j

private lemma swapPrefix_apply_inl (k j : ℕ) (i : Fin k) :
    swapPrefix k j (Sum.inl i) = if i.val < j then Sum.inr i else Sum.inl i := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    unfold swapPrefix
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      by_cases hij : i.val < j
      · have hne1 : Sum.inr i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
        have hne2 : Sum.inr i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
          intro h; cases h; dsimp at *; omega
        have hij1 : i.val < j + 1 := by omega
        simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjk⟩ := Fin.ext heq
          subst hi
          simp
        · have hne1 : Sum.inl i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
            intro h; cases h; dsimp at *; omega
          have hne2 : Sum.inl i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
          have hij1 : ¬(i.val < j + 1) := by omega
          simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [hjk, ↓reduceDIte, ih]
      have h1 : i.val < j ↔ i.val < j + 1 := by omega
      simp [h1]

private lemma swapPrefix_apply_inr (k j : ℕ) (i : Fin k) :
    swapPrefix k j (Sum.inr i) = if i.val < j then Sum.inl i else Sum.inr i := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    unfold swapPrefix
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      by_cases hij : i.val < j
      · have hne1 : Sum.inl i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
          intro h; cases h; dsimp at *; omega
        have hne2 : Sum.inl i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
        have hij1 : i.val < j + 1 := by omega
        simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjk⟩ := Fin.ext heq
          subst hi
          simp
        · have hne1 : Sum.inr i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
          have hne2 : Sum.inr i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
            intro h; cases h; dsimp at *; omega
          have hij1 : ¬(i.val < j + 1) := by omega
          simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [hjk, ↓reduceDIte, ih]
      have h1 : i.val < j ↔ i.val < j + 1 := by omega
      simp [h1]

private lemma swapPrefix_eq_sumComm (k : ℕ) :
    swapPrefix k k = Equiv.sumComm (Fin k) (Fin k) := by
  ext x
  cases x with
  | inl i => simp [swapPrefix_apply_inl, i.isLt]
  | inr i => simp [swapPrefix_apply_inr, i.isLt]

private lemma sign_swapPrefix (k j : ℕ) (hj : j ≤ k) :
    ((Equiv.Perm.sign (swapPrefix k j) : ℤ)) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    have hjk : j < k := by omega
    simp only [swapPrefix, hjk, ↓reduceDIte, map_mul, Units.val_mul]
    rw [Equiv.Perm.sign_swap (by simp), ih (by omega)]
    simp [pow_succ']

private lemma sign_sumComm_fin (k : ℕ) :
    ((Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) : ℤ)) = (-1 : ℤ) ^ k := by
  rw [← swapPrefix_eq_sumComm]
  exact sign_swapPrefix k k (le_refl k)

private lemma det_fromBlocks_zero₂₂ {k : ℕ} (E A C : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks E A C 0).det = (-1 : ℤ) ^ k * A.det * C.det := by
  let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsub : (Matrix.fromBlocks E A C 0).submatrix σ id = Matrix.fromBlocks C 0 E A := by
    ext x y
    cases x <;> cases y <;> rfl
  have hperm := Matrix.det_permute σ (Matrix.fromBlocks E A C 0)
  rw [hsub, Matrix.det_fromBlocks_zero₁₂, sign_sumComm_fin, Int.cast_id] at hperm
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Matrix.fromBlocks E A C 0).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (Matrix.fromBlocks E A C 0).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * (C.det * A.det) := by rw [← hperm]
    _ = (-1 : ℤ) ^ k * A.det * C.det := by ring

private lemma det_fromBlocks_zero₁₁ {k : ℕ} (B C D : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks 0 B C D).det = (-1 : ℤ) ^ k * B.det * C.det := by
  let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsub : (Matrix.fromBlocks 0 B C D).submatrix σ id = Matrix.fromBlocks C D 0 B := by
    ext x y
    cases x <;> cases y <;> rfl
  have hperm := Matrix.det_permute σ (Matrix.fromBlocks 0 B C D)
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, sign_sumComm_fin, Int.cast_id] at hperm
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Matrix.fromBlocks 0 B C D).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (Matrix.fromBlocks 0 B C D).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * (C.det * B.det) := by rw [← hperm]
    _ = (-1 : ℤ) ^ k * B.det * C.det := by ring

private def evenOddEquiv (m : ℕ) : Fin ((m + 1) / 2) ⊕ Fin (m / 2) ≃ Fin m where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma Hdet_rec (m : ℕ) : Hdet m = hdet ((m + 1) / 2) * Hdet (m / 2) := by
  unfold Hdet hdet
  have hsub :
      (mHMat m).submatrix (evenOddEquiv m) (evenOddEquiv m) =
        Matrix.fromBlocks (mhMat ((m + 1) / 2)) 0 0 (mHMat (m / 2)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mHMat, mhMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁]
        have h1 : 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have h1 : 2 * i.val + (2 * j.val + 1) + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + 2 * j.val + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquiv m) (mHMat m), hsub,
    Matrix.det_fromBlocks_zero₂₁]

private def evenOddEquivEven (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma hdet_even (k : ℕ) : hdet (2 * k) = (-1 : ℤ) ^ k * hdet k ^ 2 := by
  unfold hdet
  let E : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => rueppelFn (2 * i.val + 2 * j.val)
  have hsub :
      (mhMat (2 * k)).submatrix (evenOddEquivEven k) (evenOddEquivEven k) =
        Matrix.fromBlocks E (mhMat k) (mhMat k) 0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [Matrix.submatrix_apply, mhMat, evenOddEquivEven, E]
      | inr j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have h1 : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have h1 : 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquivEven k) (mhMat (2 * k)), hsub,
    det_fromBlocks_zero₂₂]
  ring

private def oddSplitEquiv (k : ℕ) : Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨2 * (i.val + 1), by omega⟩
    | Sum.inr (Sum.inr j) => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h0 : x.val = 0 then
      Sum.inl ()
    else if h2 : x.val % 2 = 0 then
      Sum.inr (Sum.inl ⟨x.val / 2 - 1, by omega⟩)
    else
      Sum.inr (Sum.inr ⟨x.val / 2, by omega⟩)
  left_inv x := by
    cases x with
    | inl u =>
      cases u
      simp
    | inr y =>
      cases y with
      | inl i =>
        simp only [show ¬(2 * (i.val + 1) = 0) by omega,
          show (2 * (i.val + 1)) % 2 = 0 by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
      | inr j =>
        simp only [show ¬(2 * j.val + 1 = 0) by omega,
          show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
  right_inv x := by
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]; ext; dsimp; omega
    · by_cases h2 : x.val % 2 = 0
      · simp only [h0, h2, ↓reduceDIte]; ext; dsimp; omega
      · simp only [h0, h2, ↓reduceDIte]; ext; dsimp; omega

private lemma hdet_odd (k : ℕ) : hdet (2 * k + 1) = (-1 : ℤ) ^ k * Hdet k ^ 2 := by
  unfold hdet Hdet
  let v : Matrix (Fin k ⊕ Fin k) Unit ℤ :=
    Matrix.of fun x _ =>
      match x with
      | Sum.inl _ => 0
      | Sum.inr i => rueppelFn i.val
  let vT : Matrix Unit (Fin k ⊕ Fin k) ℤ :=
    Matrix.of fun _ y =>
      match y with
      | Sum.inl _ => 0
      | Sum.inr j => rueppelFn j.val
  let N : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ :=
    Matrix.fromBlocks 0 (mHMat k) (mHMat k) 0
  have hsub :
      (mhMat (2 * k + 1)).submatrix (oddSplitEquiv k) (oddSplitEquiv k) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N := by
    ext x y
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl u' =>
        cases u'
        simp [Matrix.submatrix_apply, mhMat, oddSplitEquiv, rueppelFn_zero]
      | inr y' =>
        cases y' with
        | inl j =>
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, vT]
          have h1 : 0 + 2 * (j.val + 1) = 2 * j.val + 2 := by omega
          rw [h1, rueppelFn_two_mul_add_two]
        | inr j =>
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, vT]
          have h1 : 0 + (2 * j.val + 1) = 2 * j.val + 1 := by omega
          rw [h1, rueppelFn_two_mul_add_one]
    | inr x' =>
      cases x' with
      | inl i =>
        cases y with
        | inl u' =>
          cases u'
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, v]
          have h1 : 2 * (i.val + 1) + 0 = 2 * i.val + 2 := by omega
          rw [h1, rueppelFn_two_mul_add_two]
        | inr y' =>
          cases y' with
          | inl j =>
            simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₁₁,
              Matrix.zero_apply]
            have h1 : 2 * (i.val + 1) + 2 * (j.val + 1) = 2 * (i.val + j.val + 1) + 2 := by omega
            rw [h1, rueppelFn_two_mul_add_two]
          | inr j =>
            simp only [Matrix.submatrix_apply, mhMat, mHMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₁₂]
            have h1 : 2 * (i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val + 1) + 1 := by omega
            rw [h1, rueppelFn_two_mul_add_one]
      | inr i =>
        cases y with
        | inl u' =>
          cases u'
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, v]
          have h1 : 2 * i.val + 1 + 0 = 2 * i.val + 1 := by omega
          rw [h1, rueppelFn_two_mul_add_one]
        | inr y' =>
          cases y' with
          | inl j =>
            simp only [Matrix.submatrix_apply, mhMat, mHMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₂₁]
            have h1 : 2 * i.val + 1 + 2 * (j.val + 1) = 2 * (i.val + j.val + 1) + 1 := by omega
            rw [h1, rueppelFn_two_mul_add_one]
          | inr j =>
            simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply]
            have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
            rw [h1, rueppelFn_two_mul_add_two]
  let L : Matrix (Unit ⊕ (Fin k ⊕ Fin k)) (Unit ⊕ (Fin k ⊕ Fin k)) ℤ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 (-v) (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ)
  have hLdet : L.det = 1 := by
    simp [L]
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => -(rueppelFn i.val * rueppelFn j.val)
  have hmul :
      L * Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT 0 (Matrix.fromBlocks 0 (mHMat k) (mHMat k) D) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul,
      add_zero, Matrix.neg_mul, neg_add_cancel]
    congr 1
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply, v, vT, N, D]
  have hdet_eq :
      (Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N).det =
        (L * Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N).det := by
    rw [Matrix.det_mul, hLdet, one_mul]
  rw [← Matrix.det_submatrix_equiv_self (oddSplitEquiv k) (mhMat (2 * k + 1)), hsub, hdet_eq,
    hmul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_fromBlocks_zero₁₁]
  ring

private lemma hdet_and_Hdet_sq (m : ℕ) : hdet m = (-1 : ℤ) ^ (m / 2) ∧ Hdet m ^ 2 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [hdet, Hdet, mhMat, mHMat]
    · by_cases hmod : m % 2 = 0
      · set k := m / 2
        have hmk : m = 2 * k := by omega
        have hklt : k < m := by omega
        have ⟨hhk, hHk⟩ := ih k hklt
        rw [hmk]
        have hh2k : hdet (2 * k) = (-1 : ℤ) ^ k := by
          rw [hdet_even, hhk]
          have hsq : ((-1 : ℤ) ^ (k / 2)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hsq, mul_one]
        have hH2k : Hdet (2 * k) ^ 2 = 1 := by
          rw [Hdet_rec]
          have h1 : (2 * k + 1) / 2 = k := by omega
          have h2 : (2 * k) / 2 = k := by omega
          rw [h1, h2, mul_pow, hhk, hHk, mul_one]
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact ⟨by simpa [show (2 * k) / 2 = k by omega] using hh2k, hH2k⟩
      · set k := m / 2
        have hmk : m = 2 * k + 1 := by omega
        have hklt : k < m := by omega
        have ⟨_, hHk⟩ := ih k hklt
        rw [hmk]
        have hh2k1 : hdet (2 * k + 1) = (-1 : ℤ) ^ k := by
          rw [hdet_odd, hHk, mul_one]
        have hhk1_sq : hdet (k + 1) ^ 2 = 1 := by
          by_cases hk0 : k = 0
          · rw [hk0] at hh2k1 ⊢
            norm_num at hh2k1 ⊢
            rw [hh2k1]
            norm_num
          · have hk1lt : k + 1 < 2 * k + 1 := by omega
            have ⟨hhk1, _⟩ := ih (k + 1) (by omega)
            rw [hhk1, ← pow_mul, mul_comm, pow_mul]; norm_num
        have hH2k1 : Hdet (2 * k + 1) ^ 2 = 1 := by
          rw [Hdet_rec]
          have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          rw [h1, h2, mul_pow, hhk1_sq, hHk, mul_one]
        exact ⟨by simpa [show (2 * k + 1) / 2 = k by omega] using hh2k1, hH2k1⟩

private lemma hdet_formula (m : ℕ) : hdet m = (-1 : ℤ) ^ (m / 2) :=
  (hdet_and_Hdet_sq m).1

private lemma runCount_eq_sum_ge (m N : ℕ) (hN : m ≤ N) :
    (Finset.sum (Finset.range N) fun j =>
      if (m / 2 ^ j) % 2 = 1 ∧ (m / 2 ^ (j + 1)) % 2 = 0 then 1 else 0) = runCount m := by
  unfold runCount
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j _ hjm
  rw [Finset.mem_range] at hjm
  have hge : m ≤ j := by omega
  have hlt : m < 2 ^ j := lt_of_le_of_lt hge Nat.lt_two_pow_self
  have hdiv : m / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
  simp [hdiv]

private lemma runCount_one : runCount 1 = 1 := by
  decide

private lemma runCount_two_mul {k : ℕ} (hk : 1 ≤ k) : runCount (2 * k) = runCount k := by
  conv_lhs => unfold runCount
  rw [show Finset.range (2 * k) = Finset.range ((2 * k - 1) + 1) by congr 1; omega,
    Finset.sum_range_succ']
  have h0 : (if (2 * k / 2 ^ 0) % 2 = 1 ∧ (2 * k / 2 ^ (0 + 1)) % 2 = 0 then 1 else 0) = 0 := by
    simp
  rw [h0, add_zero]
  have hcongr :
      (Finset.sum (Finset.range (2 * k - 1)) fun j =>
        if (2 * k / 2 ^ (j + 1)) % 2 = 1 ∧ (2 * k / 2 ^ (j + 1 + 1)) % 2 = 0 then 1 else 0) =
      (Finset.sum (Finset.range (2 * k - 1)) fun j =>
        if (k / 2 ^ j) % 2 = 1 ∧ (k / 2 ^ (j + 1)) % 2 = 0 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    have h1 : 2 * k / 2 ^ (j + 1) = k / 2 ^ j := by
      rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]
    have h2 : 2 * k / 2 ^ (j + 1 + 1) = k / 2 ^ (j + 1) := by
      rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]
    rw [h1, h2]
  rw [hcongr]
  exact runCount_eq_sum_ge k (2 * k - 1) (by omega)

private lemma runCount_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    runCount (2 * k + 1) = runCount k + if k % 2 = 0 then 1 else 0 := by
  conv_lhs => unfold runCount
  rw [Finset.sum_range_succ']
  have h0 :
      (if ((2 * k + 1) / 2 ^ 0) % 2 = 1 ∧ ((2 * k + 1) / 2 ^ (0 + 1)) % 2 = 0 then 1 else 0) =
        if k % 2 = 0 then 1 else 0 := by
    have ha : (2 * k + 1) % 2 = 1 := by omega
    have hb : (2 * k + 1) / 2 = k := by omega
    simp [ha, hb]
  rw [h0]
  have hcongr :
      (Finset.sum (Finset.range (2 * k)) fun j =>
        if ((2 * k + 1) / 2 ^ (j + 1)) % 2 = 1 ∧ ((2 * k + 1) / 2 ^ (j + 1 + 1)) % 2 = 0 then 1 else 0) =
      (Finset.sum (Finset.range (2 * k)) fun j =>
        if (k / 2 ^ j) % 2 = 1 ∧ (k / 2 ^ (j + 1)) % 2 = 0 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    have h1 : (2 * k + 1) / 2 ^ (j + 1) = k / 2 ^ j := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (2 * k + 1) / 2 = k := by omega
      rw [this]
    have h2 : (2 * k + 1) / 2 ^ (j + 1 + 1) = k / 2 ^ (j + 1) := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (2 * k + 1) / 2 = k := by omega
      rw [this]
    rw [h1, h2]
  rw [hcongr, runCount_eq_sum_ge k (2 * k) (by omega)]

private lemma signed_prod_eq (m : ℕ) (hm : 1 ≤ m) :
    (-1 : ℤ) ^ (m - 1) * hdet m * Hdet m = -(-1 : ℤ) ^ runCount m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hh1 : hdet 1 = 1 := by rw [hdet_formula]; norm_num
      have hH1 : Hdet 1 = 1 := by
        rw [Hdet_rec]
        have hh1' : hdet 1 = 1 := hh1
        have hH0 : Hdet 0 = 1 := by simp [Hdet, mHMat]
        simp [hh1', hH0]
      rw [hh1, hH1, runCount_one]
      norm_num
    · by_cases hmod : m % 2 = 0
      · set k := m / 2
        have hmk : m = 2 * k := by omega
        have hk1 : 1 ≤ k := by omega
        have hklt : k < m := by omega
        have ihk := ih k hklt hk1
        rw [hmk, runCount_two_mul hk1, ← ihk]
        rw [hdet_formula (2 * k), Hdet_rec (2 * k)]
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        rw [h1, h2]
        have hexp : (-1 : ℤ) ^ (2 * k - 1) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k - 1) := by
          rw [← pow_add]
          have hadd : 2 * k - 1 + k = 2 * k + (k - 1) := by omega
          rw [hadd, pow_add, pow_mul]
          norm_num
        rw [hexp, mul_assoc]
      · set k := m / 2
        have hmk : m = 2 * k + 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hklt : k < m := by omega
        have ihk := ih k hklt hk1
        rw [hmk, runCount_two_mul_add_one hk1]
        rw [hdet_formula (2 * k + 1), Hdet_rec (2 * k + 1)]
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [h1, h2, hdet_formula (k + 1)]
        have h2k : (-1 : ℤ) ^ (2 * k + 1 - 1) = 1 := by
          have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this, pow_mul]; norm_num
        rw [h2k, one_mul]
        rw [hdet_formula k] at ihk
        by_cases hkeven : k % 2 = 0
        · simp only [hkeven, ↓reduceIte, pow_succ]
          have hdiv : (k + 1) / 2 = k / 2 := by omega
          have hsign : (-1 : ℤ) ^ k = -(-1 : ℤ) ^ (k - 1) := by
            have hksucc : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hksucc, pow_succ]
            ring
          rw [hdiv, hsign]
          linarith
        · simp only [hkeven, ↓reduceIte, add_zero]
          have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
          have hsign1 : (-1 : ℤ) ^ k = -(-1 : ℤ) ^ (k - 1) := by
            have hksucc : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hksucc, pow_succ]
            ring
          have hsign2 : (-1 : ℤ) ^ (k / 2 + 1) = -(-1 : ℤ) ^ (k / 2) := by
            rw [pow_succ]; ring
          rw [hdiv, ← mul_assoc, hsign1, hsign2]
          have hneg : (-(-1 : ℤ) ^ (k - 1)) * (-(-1 : ℤ) ^ (k / 2)) =
              (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (k / 2) := by ring
          rw [hneg]
          exact ihk

private lemma rueppel_coeff_eq (k : ℕ) [Decidable (∃ j : ℕ, k = 2 ^ j - 1)] :
    (if ∃ j : ℕ, k = 2 ^ j - 1 then (1 : ℤ) else 0) = rueppelFn k := by
  unfold rueppelFn
  have hiff : (∃ j : ℕ, k = 2 ^ j - 1) ↔ k + 1 = 2 ^ Nat.log2 (k + 1) := by
    constructor
    · rintro ⟨j, rfl⟩
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hk1 : 2 ^ j - 1 + 1 = 2 ^ j := by omega
      rw [hk1]
      have hlog : Nat.log2 (2 ^ j) = j := by
        rw [Nat.log2_eq_iff (by omega)]
        exact ⟨le_rfl, Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)⟩
      rw [hlog]
    · intro h
      refine ⟨Nat.log2 (k + 1), ?_⟩
      omega
  exact if_congr hiff rfl rfl

private lemma det_lower_tri_unit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hlo : ∀ i j : Fin m, i.val < j.val → M i j = 0)
    (hdiag : ∀ i : Fin m, M i i = 1) : M.det = 1 := by
  have hbt : M.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hlo i j hij
  rw [Matrix.det_of_isLowerTriangular M hbt]
  simp [hdiag]

private lemma det_upper_tri_unit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hup : ∀ i j : Fin m, j.val < i.val → M i j = 0)
    (hdiag : ∀ i : Fin m, M i i = 1) : M.det = 1 := by
  have hbt : M.BlockTriangular id := by
    intro i j hij
    exact hup i j hij
  rw [Matrix.det_of_isUpperTriangular hbt]
  simp [hdiag]

private lemma hankel_inv_det (g a : ℕ → ℤ) (hg0 : g 0 = 1) (ha0 : a 0 = 1)
    (hconv : ∀ m : ℕ, (Finset.range (m + 1)).sum (fun k => a k * g (m - k)) = if m = 0 then 1 else 0)
    (n : ℕ) :
    (Matrix.of (fun i j : Fin (n + 1) => a (i.val + j.val))).det =
      (-1 : ℤ) ^ n * (Matrix.of (fun i j : Fin n => g (i.val + j.val + 2))).det := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => if j.val ≤ i.val then g (i.val - j.val) else 0
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => a (i.val + j.val)
  let G2 : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => g (i.val + j.val + 2)
  let U : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if i.val ≤ j.val then a (j.val - i.val) else 0
  have hLdet : L.det = 1 := by
    apply det_lower_tri_unit L
    · intro i j hij
      simp only [L, Matrix.of_apply, show ¬(j.val ≤ i.val) by omega, ↓reduceIte]
    · intro i
      simp [L, hg0]
  have hUdet : U.det = 1 := by
    apply det_upper_tri_unit U
    · intro i j hij
      simp only [U, Matrix.of_apply, show ¬(i.val ≤ j.val) by omega, ↓reduceIte]
    · intro i
      simp [U, ha0]
  have hLH00 : (L * H) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest : (Finset.univ.sum fun k : Fin n => L 0 k.succ * H k.succ 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [L]
    rw [hrest, add_zero]
    simp [L, H, hg0, ha0]
  have hLHs0 : ∀ i : Fin n, (L * H) i.succ 0 = 0 := by
    intro i
    rw [Matrix.mul_apply]
    have hsum : (Finset.univ.sum fun k : Fin (n + 1) => L i.succ k * H k 0) =
        (Finset.range (i.val + 1 + 1)).sum (fun k => a k * g (i.val + 1 - k)) := by
      simp only [L, H, Matrix.of_apply, Fin.val_succ, Fin.val_zero]
      rw [Fin.sum_univ_eq_sum_range (fun k => (if k ≤ i.val + 1 then g (i.val + 1 - k) else 0) * a (k + 0))]
      have hle : i.val + 1 + 1 ≤ n + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hle)]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [Nat.add_zero, show k ≤ i.val + 1 by omega, ↓reduceIte, mul_comm]
      · intro k _ hk
        rw [Finset.mem_range] at hk
        simp [show ¬(k ≤ i.val + 1) by omega]
    rw [hsum, hconv (i.val + 1)]
    simp
  have hsub : (L * H).submatrix Fin.succ Fin.succ = (-G2) * U := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.neg_apply]
    have hlhs : (Finset.univ.sum fun k : Fin (n + 1) => L i.succ k * H k j.succ) =
        (Finset.range (i.val + 2)).sum (fun k => a (j.val + 1 + k) * g (i.val + 1 - k)) := by
      simp only [L, H, Matrix.of_apply, Fin.val_succ]
      rw [Fin.sum_univ_eq_sum_range (fun k => (if k ≤ i.val + 1 then g (i.val + 1 - k) else 0) * a (k + (j.val + 1)))]
      have hle : i.val + 2 ≤ n + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hle)]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [show k ≤ i.val + 1 by omega, ↓reduceIte]
        rw [mul_comm, Nat.add_comm k (j.val + 1)]
      · intro k _ hk
        rw [Finset.mem_range] at hk
        simp [show ¬(k ≤ i.val + 1) by omega]
    have hrhs : (Finset.univ.sum fun v : Fin n => -G2 i v * U v j) =
        -((Finset.range (j.val + 1)).sum (fun u => a u * g (i.val + j.val + 2 - u))) := by
      simp only [G2, U, Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range (fun v => -g (i.val + v + 2) * (if v ≤ j.val then a (j.val - v) else 0))]
      have hle : j.val + 1 ≤ n := by omega
      rw [← Finset.sum_subset (Finset.range_mono hle)]
      · rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect (fun u => -(a u * g (i.val + j.val + 2 - u))) (j.val + 1)]
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.mem_range] at hv
        simp only [show v ≤ j.val by omega, ↓reduceIte]
        have h1 : j.val + 1 - 1 - v = j.val - v := by omega
        have h2 : i.val + j.val + 2 - (j.val - v) = i.val + v + 2 := by omega
        rw [h1, h2]
        ring
      · intro v _ hv
        rw [Finset.mem_range] at hv
        simp [show ¬(v ≤ j.val) by omega]
    rw [hlhs, hrhs]
    have hc := hconv (i.val + j.val + 2)
    have hsplit : i.val + j.val + 2 + 1 = (j.val + 1) + (i.val + 2) := by omega
    rw [hsplit, Finset.sum_range_add] at hc
    have hzero : (if i.val + j.val + 2 = 0 then (1 : ℤ) else 0) = 0 := by simp
    rw [hzero] at hc
    have h2 : (Finset.range (i.val + 2)).sum (fun k => a (j.val + 1 + k) * g (i.val + j.val + 2 - (j.val + 1 + k))) =
        (Finset.range (i.val + 2)).sum (fun k => a (j.val + 1 + k) * g (i.val + 1 - k)) := by
      apply Finset.sum_congr rfl
      intro k _
      have heq : i.val + j.val + 2 - (j.val + 1 + k) = i.val + 1 - k := by omega
      rw [heq]
    rw [h2] at hc
    linarith
  have hdetLH : (L * H).det = ((-G2) * U).det := by
    rw [Matrix.det_succ_column_zero (L * H), Fin.sum_univ_succ]
    have hrest : (Finset.univ.sum fun i : Fin n =>
        (-1 : ℤ) ^ i.succ.val * (L * H) i.succ 0 * ((L * H).submatrix i.succ.succAbove Fin.succ).det) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hLHs0 i]
      ring
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hLH00, one_mul, Fin.succAbove_zero, hsub]
  have hdet : H.det = (-1 : ℤ) ^ n * G2.det := by
    calc
      H.det = L.det * H.det := by rw [hLdet, one_mul]
      _ = (L * H).det := by rw [Matrix.det_mul]
      _ = ((-G2) * U).det := hdetLH
      _ = (-G2).det * U.det := by rw [Matrix.det_mul]
      _ = (-1 : ℤ) ^ n * G2.det := by rw [hUdet, mul_one, Matrix.det_neg, Fintype.card_fin]
  exact hdet

private lemma neg_one_pow_choose_two (n : ℕ) :
    (-1 : ℤ) ^ Nat.choose n 2 = (-1 : ℤ) ^ (n / 2) := by
  have hpar : Nat.choose n 2 % 2 = (n / 2) % 2 := by
    rw [Nat.choose_two_right]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h1 : (k + k) / 2 = k := by omega
      have h2 : (k + k) * (k + k - 1) / 2 = k * (2 * k - 1) := by
        have : (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) := by
          cases k with
          | zero => simp
          | succ m => ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      rw [h1, h2]
      cases k with
      | zero => simp
      | succ m =>
        have hodd : (2 * (m + 1) - 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
    · subst hk
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
        have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
          have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this]; ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      rw [h1, h2, Nat.mul_mod]
      have hodd : (2 * k + 1) % 2 = 1 := by omega
      rw [hodd, one_mul, Nat.mod_mod]
  rw [← Nat.div_add_mod (Nat.choose n 2) 2, ← Nat.div_add_mod (n / 2) 2, hpar]
  simp [pow_add, pow_mul]

private lemma filter_runCount_eq (n : ℕ) :
    ((Finset.range (n + 1)).filter
      (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)).card = runCount n := by
  rw [Finset.card_filter]
  have hcongr :
      (Finset.range (n + 1)).sum (fun i => if n.testBit i = true ∧ n.testBit (i + 1) = false then 1 else 0) =
      (Finset.range (n + 1)).sum (fun i => if (n / 2 ^ i) % 2 = 1 ∧ (n / 2 ^ (i + 1)) % 2 = 0 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    have ht1 : n.testBit i = true ↔ (n / 2 ^ i) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp
    have ht2 : n.testBit (i + 1) = false ↔ (n / 2 ^ (i + 1)) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hmod := Nat.mod_two_eq_zero_or_one (n / 2 ^ (i + 1))
      simp only [decide_eq_false_iff_not]
      omega
    simp [ht1, ht2]
  rw [hcongr]
  exact runCount_eq_sum_ge n (n + 1) (Nat.le_succ n)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  dsimp only [wishpool_target_prop]
  set rueppel : PowerSeries ℤ := PowerSeries.mk fun k => if ∃ j : ℕ, k = 2 ^ j - 1 then 1 else 0
  set gPoly : PowerSeries ℤ := 1 + PowerSeries.X * rueppel
  set series : PowerSeries ℤ := PowerSeries.invOfUnit gPoly 1
  have hgConst : PowerSeries.constantCoeff gPoly = (1 : ℤˣ) := by
    simp [gPoly]
  have hmul : series * gPoly = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_invOfUnit gPoly 1 hgConst
  have hg0 : PowerSeries.coeff 0 gPoly = 1 := by
    simp [gPoly]
  have ha0 : PowerSeries.coeff 0 series = 1 := by
    have h0 := congr_arg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_one, PowerSeries.coeff_one] at h0
    simpa using h0
  have hconv : ∀ m : ℕ,
      (Finset.range (m + 1)).sum (fun k => PowerSeries.coeff k series * PowerSeries.coeff (m - k) gPoly) =
        if m = 0 then 1 else 0 := by
    intro m
    have hm := congr_arg (PowerSeries.coeff m) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => PowerSeries.coeff x series * PowerSeries.coeff y gPoly),
      PowerSeries.coeff_one] at hm
    exact hm
  have hg2 : ∀ k : ℕ, PowerSeries.coeff (k + 2) gPoly = rueppelFn (k + 1) := by
    intro k
    have h1 : PowerSeries.coeff (k + 2) gPoly = PowerSeries.coeff (k + 1) rueppel := by
      simp [gPoly, PowerSeries.coeff_succ_X_mul]
    rw [h1]
    simp only [rueppel, PowerSeries.coeff_mk]
    exact rueppel_coeff_eq (k + 1)
  intro n
  have hdet_eq :
      (Matrix.of (fun i j : Fin (n + 1) => PowerSeries.coeff (i.val + j.val) series)).det =
        (-1 : ℤ) ^ n * Hdet n := by
    rw [hankel_inv_det (fun k => PowerSeries.coeff k gPoly) (fun k => PowerSeries.coeff k series) hg0 ha0 hconv n]
    congr 1
    unfold Hdet mHMat
    congr 1
    ext i j
    exact hg2 (i.val + j.val)
  rw [hdet_eq, filter_runCount_eq n, neg_one_pow_choose_two n]
  by_cases hn : n = 0
  · subst hn
    simp [Hdet, mHMat, runCount]
  · have hn1 : 1 ≤ n := by omega
    have hprod := signed_prod_eq n hn1
    rw [hdet_formula n] at hprod
    have hh : (-1 : ℤ) ^ n * Hdet n = (-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ runCount n := by
      have hsign : (-1 : ℤ) ^ n = -(-1 : ℤ) ^ (n - 1) := by
        have hns : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hns, pow_succ]
        ring
      have hsq : (-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (n / 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        (-1 : ℤ) ^ n * Hdet n
            = (-1 : ℤ) ^ (n / 2) * ((-1 : ℤ) ^ (n / 2) * ((-1 : ℤ) ^ n * Hdet n)) := by
              rw [← mul_assoc, hsq, one_mul]
        _ = (-1 : ℤ) ^ (n / 2) * (-((-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n / 2) * Hdet n)) := by
              rw [hsign]; ring
        _ = (-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ runCount n := by
              rw [hprod]; ring
    rw [hh]
    have hfact : (-1 : ℤ) ^ (n / 2) - (-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ runCount n =
        (-1 : ℤ) ^ (n / 2) * (1 - (-1 : ℤ) ^ runCount n) := by ring
    rw [hfact, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rcases Nat.mod_two_eq_zero_or_one (runCount n) with hpar | hpar
    · rw [hpar]
      have heven : Even (runCount n) := Nat.even_iff.mpr hpar
      rw [heven.neg_one_pow]
      norm_num
    · rw [hpar]
      have hodd : Odd (runCount n) := Nat.odd_iff.mpr hpar
      rw [hodd.neg_one_pow]
      norm_num
