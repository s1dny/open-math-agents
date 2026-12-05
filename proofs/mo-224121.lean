import OMAStatements.S_mo_224121

-- Credit: Aiden Sidny (@s1dny)
-- A four-dimensional integer counterexample to the first inequality at k = 15.
open Matrix
open scoped ComplexOrder
private abbrev M := Matrix (Fin 4) (Fin 4) ℤ
private def A : M := !![238368743, 15367283, -15909961, 12213253;
  15367283, 215470758, -44327172, -29261345;
  -15909961, -44327172, 158568766, -52515476;
  12213253, -29261345, -52515476, 205220169]
private def B : M := diagonal ![100000000,32000000,18000000,6000000]
private abbrev f := Int.castRingHom ℂ

-- Decompose the strictly diagonally dominant A into a positive diagonal
-- and the weighted Gram matrix of six signed coordinate differences or sums.
private def R : Matrix (Fin 6) (Fin 4) ℤ :=
  !![1,1,0,0; 1,0,-1,0; 1,0,0,1; 0,1,-1,0; 0,1,0,-1; 0,0,1,-1]
private def w : Fin 6 → ℤ := ![15367283,15909961,12213253,44327172,29261345,52515476]
private def d : Fin 4 → ℤ := ![194878246,126514958,45816157,111230095]
private theorem posA : (f.mapMatrix A).PosDef := by
  have he : A = diagonal d + R.transpose * diagonal w * R := by decide +kernel
  rw [he, map_add]
  have hd : (f.mapMatrix (diagonal d)).PosDef := by
    change (diagonal d |>.map f).PosDef
    rw [Matrix.diagonal_map (by simp)]
    apply PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [d, f]
  have hw : (f.mapMatrix (diagonal w)).PosDef := by
    change (diagonal w |>.map f).PosDef
    rw [Matrix.diagonal_map (by simp)]
    apply PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [w, f]
  apply hd.add_posSemidef
  change ((R.transpose * diagonal w * R).map f).PosSemidef
  rw [Matrix.map_mul, Matrix.map_mul]
  have ht : R.transpose.map f = (R.map f)ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply, f]
  rw [ht]
  exact hw.posSemidef.conjTranspose_mul_mul_same (R.map f)

private theorem posB : (f.mapMatrix B).PosDef := by
  change ((diagonal (![100000000,32000000,18000000,6000000] : Fin 4 → ℤ)).map f).PosDef
  rw [Matrix.diagonal_map (map_zero f)]
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [f]

-- Expand only the determinants. The kernel evaluates the resulting integer comparison.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem bad :
    (A ^ 60 + (A * B * B * A) ^ 15 + (B * A * A * B) ^ 15 + B ^ 60).det <
    (A ^ 30 + B ^ 30).det ^ 2 := by
  simp only [det_succ_row_zero (n := 3), det_fin_three, Fin.sum_univ_four, submatrix_apply]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224121.main) := by
  intro h
  have ht := (h 4 (f.mapMatrix A) (f.mapMatrix B) posA posB 15 (by decide)).1
  change (((f.mapMatrix A ^ 30 + f.mapMatrix B ^ 30).det) ^ 2).re ≤
    (f.mapMatrix A ^ 60 + (f.mapMatrix A * f.mapMatrix B * f.mapMatrix B * f.mapMatrix A) ^ 15 +
    (f.mapMatrix B * f.mapMatrix A * f.mapMatrix A * f.mapMatrix B) ^ 15 + f.mapMatrix B ^ 60).det.re at ht
  simp only [← map_pow, ← map_mul, ← map_add, ← RingHom.map_det] at ht
  let l : ℤ := (A ^ 30 + B ^ 30).det ^ 2
  let r : ℤ := (A ^ 60 + (A * B * B * A) ^ 15 + (B * A * A * B) ^ 15 + B ^ 60).det
  change (l : ℂ).re ≤ (r : ℂ).re at ht
  rw [Complex.intCast_re, Complex.intCast_re, Int.cast_le] at ht
  exact (not_le_of_gt bad) ht
