import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Linarith

namespace CuadradosMagicos3x3.Nivel3

/-!
# Teorema #71 de MILO (`exclusion_residual_suma_fermat_c3`)

Extracto autocontenido de `FORMAL_N3/AuditoriaRamaC3_Seccion6_10.lean`
(Sección 6.10, líneas 6–28).

Reduce el sistema residual de la rama `c = 3` (`T² + K² = W²` y `W² + K² = Z²` con
`T ≠ 0`, `K ≠ 0`) a la imposibilidad de Fermat sobre tres cuadrados racionales en
progresión aritmética de diferencia cuadrada no nula (`W² - T² = K²`, `Z² - W² = K²`).
-/

theorem progresion_aritmetica_cuadrados_c3
    (T K W : ℚ) (h_norm : T ^ 2 + K ^ 2 = W ^ 2) :
    W ^ 2 - T ^ 2 = K ^ 2 ∧ (W ^ 2 + K ^ 2) - W ^ 2 = K ^ 2 := by
  constructor <;> linarith

theorem progresion_estricta_cuadrados_c3
    (T K W : ℚ) (h_norm : T ^ 2 + K ^ 2 = W ^ 2)
    (hT_ne : T ≠ 0) (hK_ne : K ≠ 0) :
    0 < T ^ 2 ∧ T ^ 2 < W ^ 2 ∧ W ^ 2 < W ^ 2 + K ^ 2 := by
  have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT_ne
  have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK_ne
  exact ⟨hT2, by linarith, by linarith⟩

theorem exclusion_residual_suma_fermat_c3
    (T K W Z : ℚ) (h_norm : T ^ 2 + K ^ 2 = W ^ 2)
    (h_cuarto_eje : W ^ 2 + K ^ 2 = Z ^ 2)
    (hT_ne : T ≠ 0) (hK_ne : K ≠ 0)
    (h_fermat : ∀ a b c d : ℚ, a ≠ 0 → d ≠ 0 →
      b ^ 2 - a ^ 2 = d ^ 2 → c ^ 2 - b ^ 2 = d ^ 2 → False) : False := by
  have h := progresion_aritmetica_cuadrados_c3 T K W h_norm
  apply h_fermat T W Z K hT_ne hK_ne h.1
  rw [← h_cuarto_eje]
  exact h.2

#print axioms progresion_aritmetica_cuadrados_c3
#print axioms progresion_estricta_cuadrados_c3
#print axioms exclusion_residual_suma_fermat_c3

end CuadradosMagicos3x3.Nivel3
