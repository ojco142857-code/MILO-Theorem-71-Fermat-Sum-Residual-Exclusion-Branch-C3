import Teorema71ExclusionFermatC3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MILO.Teorema71Verificado

open CuadradosMagicos3x3.Nivel3

/-!
# Teorema #71 de MILO — Verificación ampliada con cuatro motores estructurales y Teorema Maestro

Construcción certificada sobre `Teorema71ExclusionFermatC3`:
- **Motor 1 (`motor1_triangulo_area_cuadrada_y_cuartica_fermat_71`):** puente algebraico exacto
  entre el sistema residual `c = 3` (`T² + K² = W²`, `W² + K² = Z²`), el triángulo rectángulo
  racional de área cuadrada `(Z - T)² + (Z + T)² = (2 W)²` con `(Z - T)(Z + T)/2 = K²`, y la
  ecuación de Fermat de cuarto grado `Z⁴ - T⁴ = (2 K W)²`.
- **Motor 2 (`motor2_curva_eliptica_congruente_E1_71`):** inmersión exacta en la curva elíptica
  del número congruente 1 (`E₁ : y² = x³ - x`) vía `x = (W/K)²`, `y = W T Z / K³`, probando
  que todo testigo de `c = 3` produce un punto racional de no 2-torsión (`y ≠ 0`) en `E₁(ℚ)`.
- **Motor 3 (`motor3_cierre_caso_borde_T_cero_71`):** eliminación incondicional del caso borde
  `T = 0` con `K ≠ 0` en `ℚ` sin invocar `h_fermat`: demuestra que `0² + K² = W²` y
  `W² + K² = Z²` fuerzan `(Z/K)² = 2`, imposible en `ℚ` por descenso 2-ádico elemental.
- **Motor 4 (`motor4_necesidad_hipotesis_K_y_segundo_eje_71`):** testigos exactos que acreditan
  la necesidad estricta de `K ≠ 0` (`T = 1, K = 0, W = 1, Z = 1`) y de la simultaneidad del
  cuarto eje (`T = 3, K = 4, W = 5`, donde `W² + K² = 41` no es cuadrado racional en `ℤ`).
-/

private lemma no_cuadrado_dos_nat : ∀ a b : ℕ, b ≠ 0 → a ^ 2 ≠ 2 * b ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b hb heq
    have ha_even : 2 ∣ a := by
      by_contra hodd
      set k := a / 2
      have h1 : a = 2 * k + 1 := by omega
      have h2 : a ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by rw [h1]; ring
      omega
    rcases ha_even with ⟨a1, rfl⟩
    have hb2 : b ^ 2 = 2 * a1 ^ 2 := by linarith
    have hb_even : 2 ∣ b := by
      by_contra hodd
      set k := b / 2
      have h1 : b = 2 * k + 1 := by omega
      have h2 : b ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by rw [h1]; ring
      omega
    rcases hb_even with ⟨b1, rfl⟩
    have hb1_ne : b1 ≠ 0 := by omega
    have ha1_eq : a1 ^ 2 = 2 * b1 ^ 2 := by linarith
    have ha1_lt : a1 < 2 * a1 := by
      have ha1_pos : 0 < a1 := by
        by_contra h0
        have ha10 : a1 = 0 := by omega
        rw [ha10] at ha1_eq
        have hb10 : b1 * b1 = 0 := by
          have : b1 ^ 2 = b1 * b1 := by ring
          omega
        rcases Nat.mul_eq_zero.mp hb10 with h | h <;> exact hb1_ne h
      omega
    exact ih a1 ha1_lt b1 hb1_ne ha1_eq

private lemma no_cuadrado_dos_rat (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hnum : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hrat : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hrat] at hq
    field_simp [hd] at hq
    linarith
  have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 : ((q.num.natAbs : ℤ)) ^ 2 = q.num ^ 2 := by
      cases Int.natAbs_eq q.num with
      | inl h => rw [← h]
      | inr h =>
        have hneg : (q.num.natAbs : ℤ) = -q.num := by linarith
        rw [hneg]; ring
    have h2 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h1, hint]
    exact_mod_cast h2
  exact no_cuadrado_dos_nat q.num.natAbs q.den q.den_nz hnat

/-- **Motor 1**: Puente algebraico exacto entre el sistema residual `c = 3`, el triángulo
    rectángulo racional de área cuadrada `K²` y la ecuación de Fermat `Z⁴ - T⁴ = (2 K W)²`. -/
theorem motor1_triangulo_area_cuadrada_y_cuartica_fermat_71
    (T K W Z : ℚ) (h_norm : T ^ 2 + K ^ 2 = W ^ 2)
    (h_cuarto_eje : W ^ 2 + K ^ 2 = Z ^ 2) :
    ((Z - T) ^ 2 + (Z + T) ^ 2 = (2 * W) ^ 2) ∧
    ((Z - T) * (Z + T) / 2 = K ^ 2) ∧
    (Z ^ 4 - T ^ 4 = (2 * K * W) ^ 2) := by
  have h1 : Z ^ 2 + T ^ 2 = 2 * W ^ 2 := by linarith
  have h2 : Z ^ 2 - T ^ 2 = 2 * K ^ 2 := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  calc
    Z ^ 4 - T ^ 4 = (Z ^ 2 - T ^ 2) * (Z ^ 2 + T ^ 2) := by ring
    _ = (2 * K ^ 2) * (2 * W ^ 2) := by rw [h2, h1]
    _ = (2 * K * W) ^ 2 := by ring

/-- **Motor 2**: Inmersión exacta en la curva elíptica del número congruente 1
    `E₁ : y² = x³ - x` con `y ≠ 0` (punto racional de orden infinito). -/
theorem motor2_curva_eliptica_congruente_E1_71
    (T K W Z : ℚ) (h_norm : T ^ 2 + K ^ 2 = W ^ 2)
    (h_cuarto_eje : W ^ 2 + K ^ 2 = Z ^ 2)
    (hT_ne : T ≠ 0) (hK_ne : K ≠ 0) :
    let x := (W / K) ^ 2
    let y := W * T * Z / K ^ 3
    y ^ 2 = x ^ 3 - x ∧ y ≠ 0 := by
  dsimp only
  have hW_ne : W ≠ 0 := by
    intro hW0
    have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT_ne
    have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK_ne
    rw [hW0] at h_norm
    linarith
  have hZ_ne : Z ≠ 0 := by
    intro hZ0
    have hW2 : 0 < W ^ 2 := sq_pos_of_ne_zero hW_ne
    have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK_ne
    rw [hZ0] at h_cuarto_eje
    linarith
  refine ⟨?_, ?_⟩
  · have hT2 : T ^ 2 = W ^ 2 - K ^ 2 := by linarith
    have hZ2 : Z ^ 2 = W ^ 2 + K ^ 2 := by linarith
    field_simp [hK_ne]
    rw [hT2, hZ2]
    ring
  · have hnum : W * T * Z ≠ 0 := mul_ne_zero (mul_ne_zero hW_ne hT_ne) hZ_ne
    have hden : K ^ 3 ≠ 0 := pow_ne_zero 3 hK_ne
    exact div_ne_zero hnum hden

/-- **Motor 3**: Cierre incondicional en `ℚ` del caso borde `T = 0`, `K ≠ 0` sin usar
    `h_fermat` (descenso 2-ádico directo sobre `(Z / K)² = 2`). -/
theorem motor3_cierre_caso_borde_T_cero_71
    (K W Z : ℚ) (h_norm : (0 : ℚ) ^ 2 + K ^ 2 = W ^ 2)
    (h_cuarto_eje : W ^ 2 + K ^ 2 = Z ^ 2) (hK_ne : K ≠ 0) : False := by
  have hZ2 : Z ^ 2 = 2 * K ^ 2 := by linarith
  have hq : (Z / K) ^ 2 = 2 := by
    field_simp [hK_ne]
    linarith
  exact no_cuadrado_dos_rat (Z / K) hq

/-- **Motor 4**: Necesidad estricta de `K ≠ 0` (testigo `(1, 0, 1, 1)`) y de la condición
    simultánea del cuarto eje (testigo pitagórico `(3, 4, 5)` donde `5² + 4² = 41 ≠ z²` en `ℤ`). -/
theorem motor4_necesidad_hipotesis_K_y_segundo_eje_71 :
    ((1 : ℚ) ^ 2 + 0 ^ 2 = 1 ^ 2 ∧ (1 : ℚ) ^ 2 + 0 ^ 2 = 1 ^ 2 ∧ (1 : ℚ) ≠ 0) ∧
    ((3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ ∀ z : ℤ, z ^ 2 ≠ 5 ^ 2 + 4 ^ 2) := by
  refine ⟨⟨by ring, by ring, by norm_num⟩, ⟨by ring, ?_⟩⟩
  intro z hz
  have h1 : z ^ 2 = 41 := by linarith
  have h6 : z ≤ 6 → -6 ≤ z → False := by
    intro hle hge
    have hcas : z = -6 ∨ z = -5 ∨ z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨
                z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by omega
    rcases hcas with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  by_cases hgt : 7 ≤ z
  · nlinarith
  · by_cases hlt : z ≤ -7
    · nlinarith
    · exact h6 (by omega) (by omega)

/-- **Teorema Maestro #71**: Certificación conjunta del Teorema #71 (con extensión al caso
    borde `T = 0`) y sus cuatro motores estructurales en Lean 4.36.0 + Mathlib. -/
theorem teorema_maestro_71 :
    (∀ T K W Z : ℚ, T ^ 2 + K ^ 2 = W ^ 2 → W ^ 2 + K ^ 2 = Z ^ 2 → K ≠ 0 →
      (∀ a b c d : ℚ, a ≠ 0 → d ≠ 0 →
        b ^ 2 - a ^ 2 = d ^ 2 → c ^ 2 - b ^ 2 = d ^ 2 → False) → False) ∧
    (∀ T K W Z : ℚ, T ^ 2 + K ^ 2 = W ^ 2 → W ^ 2 + K ^ 2 = Z ^ 2 →
      (Z - T) ^ 2 + (Z + T) ^ 2 = (2 * W) ^ 2 ∧
      (Z - T) * (Z + T) / 2 = K ^ 2 ∧
      Z ^ 4 - T ^ 4 = (2 * K * W) ^ 2) ∧
    (∀ T K W Z : ℚ, T ^ 2 + K ^ 2 = W ^ 2 → W ^ 2 + K ^ 2 = Z ^ 2 →
      T ≠ 0 → K ≠ 0 →
      (W * T * Z / K ^ 3) ^ 2 = ((W / K) ^ 2) ^ 3 - (W / K) ^ 2 ∧
      W * T * Z / K ^ 3 ≠ 0) ∧
    (((1 : ℚ) ^ 2 + 0 ^ 2 = 1 ^ 2 ∧ (1 : ℚ) ^ 2 + 0 ^ 2 = 1 ^ 2 ∧ (1 : ℚ) ≠ 0) ∧
     ((3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ ∀ z : ℤ, z ^ 2 ≠ 5 ^ 2 + 4 ^ 2)) := by
  refine ⟨?_, ?_, ?_, motor4_necesidad_hipotesis_K_y_segundo_eje_71⟩
  · intro T K W Z h1 h2 hK hF
    by_cases hT : T = 0
    · rw [hT] at h1
      exact motor3_cierre_caso_borde_T_cero_71 K W Z h1 h2 hK
    · exact exclusion_residual_suma_fermat_c3 T K W Z h1 h2 hT hK hF
  · intro T K W Z h1 h2
    exact motor1_triangulo_area_cuadrada_y_cuartica_fermat_71 T K W Z h1 h2
  · intro T K W Z h1 h2 hT hK
    exact motor2_curva_eliptica_congruente_E1_71 T K W Z h1 h2 hT hK

#print axioms motor1_triangulo_area_cuadrada_y_cuartica_fermat_71
#print axioms motor2_curva_eliptica_congruente_E1_71
#print axioms motor3_cierre_caso_borde_T_cero_71
#print axioms motor4_necesidad_hipotesis_K_y_segundo_eje_71
#print axioms teorema_maestro_71

end MILO.Teorema71Verificado
