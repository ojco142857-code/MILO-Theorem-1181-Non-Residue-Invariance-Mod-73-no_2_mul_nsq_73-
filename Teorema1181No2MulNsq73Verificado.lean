import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Teorema1181No2MulNsq73

namespace MILO.Teorema1181

open CuadradosMagicos3x3.Nivel3.Seccion8_83

/-!
# Teorema #1181 de MILO (`no_2_mul_nsq_73`) — Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro alrededor de `no_2_mul_nsq_73`
(Sección `8.83`, `FORMAL_N3/EscaleraSuperiorYMod289_61_8_83.lean`, líneas 56–68):

1. `orden_mersenne_y_raices_de_2_mod73`: orden multiplicativo exacto `ord_73(2) = 9`
   (`2^9 = 1`, `2^3 ≠ 1`, asociado a `2^9 - 1 = 511 = 7 * 73`), representación `32 = 2^5`
   y caracterización completa de las dos raíces cuadradas de `2` en `ZMod 73` (`32` y `41`).
2. `bicondicional_preservacion_cuadrados_mod73`: para TODO `n : ZMod 73` (incluso `n = 0`),
   `IsSquare ((2 : ZMod 73) * n) ↔ IsSquare n`.
3. `generalizacion_campo_cuadrado_no_nulo` y `familia_primos_1mod8_escalera`: generalización
   universal a cualquier cuerpo conmutativo `K` y cualquier cuadrado no nulo `c = r^2 ≠ 0`,
   instanciada en los primos `p ∈ {17, 41, 73, 89, 97, 113}` (`p ≡ 1 mod 8`).
4. `puente_diofantino_N3_exclusion_73`: puente directo sobre `G^2 + 8 * L0^2 = 289 * N_star`
   de la Sección `8.83`, deduciendo `¬ 73 ∣ G` desde `¬ IsSquare (N_star : ZMod 73)` sin
   necesitar siquiera hipótesis de coprimalidad `Nat.Coprime G N_star`.
5. `necesidad_hipotesis_y_testigos_1181`: testigos exactos para la necesidad de `¬ IsSquare n`
   (`n = 0` y `n = 1` en `ZMod 73`) y de `p ≡ 1 (mod 8)` (`n = 2` en `ZMod 61` y `ZMod 109`).
-/

/-! ### Motor 1: Orden de Mersenne `ord_73(2) = 9` y raíces cuadradas exactas de `2` -/

theorem orden_mersenne_y_raices_de_2_mod73 :
    ((2 : ZMod 73) ^ 9 = 1) ∧
    ((2 : ZMod 73) ^ 3 ≠ 1) ∧
    ((2 : ZMod 73) ^ 5 = 32) ∧
    ((32 : ZMod 73) ^ 2 = 2) ∧
    ((41 : ZMod 73) ^ 2 = 2) ∧
    (∀ r : ZMod 73, r ^ 2 = 2 ↔ r = 32 ∨ r = 41) := by
  have h1 : (2 : ZMod 73) ^ 9 = 1 := by decide
  have h2 : (2 : ZMod 73) ^ 3 ≠ 1 := by decide
  have h3 : (2 : ZMod 73) ^ 5 = 32 := by decide
  have h4 : (32 : ZMod 73) ^ 2 = 2 := by decide
  have h5 : (41 : ZMod 73) ^ 2 = 2 := by decide
  have h41 : (-32 : ZMod 73) = 41 := by decide
  have : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro r
  constructor
  · intro hr
    have hdiff : (r - 32) * (r + 32) = 0 := by
      linear_combination hr - h4
    rcases mul_eq_zero.mp hdiff with hsub | hadd
    · left; linear_combination hsub
    · right
      have : r = -32 := by linear_combination hadd
      rw [this, h41]
  · rintro (rfl | rfl)
    · exact h4
    · exact h5

/-! ### Motor 2: Preservación bicondicional de cuadrados en todo `ZMod 73` -/

theorem bicondicional_preservacion_cuadrados_mod73 (n : ZMod 73) :
    IsSquare ((2 : ZMod 73) * n) ↔ IsSquare n := by
  constructor
  · intro h2n
    by_contra hnsq
    exact no_2_mul_nsq_73 n hnsq h2n
  · rintro ⟨x, rfl⟩
    refine ⟨32 * x, ?_⟩
    have hsq32 : (32 : ZMod 73) ^ 2 = 2 := by decide
    linear_combination -hsq32 * (x * x)

/-! ### Motor 3: Generalización a cuerpos arbitrarios y primos `p ≡ 1 (mod 8)` de la escalera -/

theorem generalizacion_campo_cuadrado_no_nulo {K : Type*} [Field K] (c r n : K)
    (hcr : r ^ 2 = c) (hr : r ≠ 0) :
    IsSquare (c * n) ↔ IsSquare n := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y / r, ?_⟩
    field_simp [hr]
    linear_combination hy + hcr * n
  · rintro ⟨x, rfl⟩
    refine ⟨r * x, ?_⟩
    linear_combination -hcr * (x * x)

theorem familia_primos_1mod8_escalera :
    (∀ n : ZMod 17, ¬ IsSquare n → ¬ IsSquare ((2 : ZMod 17) * n)) ∧
    (∀ n : ZMod 41, ¬ IsSquare n → ¬ IsSquare ((2 : ZMod 41) * n)) ∧
    (∀ n : ZMod 73, ¬ IsSquare n → ¬ IsSquare ((2 : ZMod 73) * n)) ∧
    (∀ n : ZMod 89, ¬ IsSquare n → ¬ IsSquare ((2 : ZMod 89) * n)) ∧
    (∀ n : ZMod 97, ¬ IsSquare n → ¬ IsSquare ((2 : ZMod 97) * n)) ∧
    (∀ n : ZMod 113, ¬ IsSquare n → ¬ IsSquare ((2 : ZMod 113) * n)) := by
  have hr17 : (6 : ZMod 17) ^ 2 = 2 := by decide
  have hne17 : (6 : ZMod 17) ≠ 0 := by decide
  have hr41 : (17 : ZMod 41) ^ 2 = 2 := by decide
  have hne41 : (17 : ZMod 41) ≠ 0 := by decide
  have hr89 : (25 : ZMod 89) ^ 2 = 2 := by decide
  have hne89 : (25 : ZMod 89) ≠ 0 := by decide
  have hr97 : (14 : ZMod 97) ^ 2 = 2 := by decide
  have hne97 : (14 : ZMod 97) ≠ 0 := by decide
  have hr113 : (51 : ZMod 113) ^ 2 = 2 := by decide
  have hne113 : (51 : ZMod 113) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 113) := ⟨by norm_num⟩
  refine ⟨?_, ?_, no_2_mul_nsq_73, ?_, ?_, ?_⟩
  · intro n hn h2; exact hn ((generalizacion_campo_cuadrado_no_nulo (2 : ZMod 17) 6 n hr17 hne17).mp h2)
  · intro n hn h2; exact hn ((generalizacion_campo_cuadrado_no_nulo (2 : ZMod 41) 17 n hr41 hne41).mp h2)
  · intro n hn h2; exact hn ((generalizacion_campo_cuadrado_no_nulo (2 : ZMod 89) 25 n hr89 hne89).mp h2)
  · intro n hn h2; exact hn ((generalizacion_campo_cuadrado_no_nulo (2 : ZMod 97) 14 n hr97 hne97).mp h2)
  · intro n hn h2; exact hn ((generalizacion_campo_cuadrado_no_nulo (2 : ZMod 113) 51 n hr113 hne113).mp h2)

/-! ### Motor 4: Puente diofántico directo a `N_3` (Sección `8.83`: `G^2 + 8 L_0^2 = 289 N_*`) -/

/-- Notar que ni siquiera se requiere `Nat.Coprime G N_star`, pues `¬ IsSquare (N_star : ZMod 73)`
    descarta automáticamente `N_star ≡ 0 (mod 73)` (ya que `0 = 0^2` sí es cuadrado). -/
theorem puente_diofantino_N3_exclusion_73 (G L0 N_star : ℕ)
    (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star)
    (hN_nsq : ¬ IsSquare (N_star : ZMod 73)) :
    ¬ 73 ∣ G := by
  intro h73G
  have h17ne : (17 : ZMod 73) ≠ 0 := by decide
  have : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  have hZ : ((G ^ 2 + 8 * L0 ^ 2 : ℕ) : ZMod 73) = ((289 * N_star : ℕ) : ZMod 73) := by
    rw [hN]
  push_cast at hZ
  have hG0 : (G : ZMod 73) = 0 := (ZMod.natCast_eq_zero_iff G 73).mpr h73G
  rw [hG0] at hZ
  have h2N_sq : IsSquare ((2 : ZMod 73) * (N_star : ZMod 73)) := by
    refine ⟨4 * (L0 : ZMod 73) / 17, ?_⟩
    field_simp [h17ne]
    have h289 : (289 : ZMod 73) = 17 ^ 2 := by norm_num
    rw [h289] at hZ
    linear_combination -2 * hZ
  exact no_2_mul_nsq_73 (N_star : ZMod 73) hN_nsq h2N_sq

/-! ### Motor 5: Necesidad de hipótesis y testigos exactos -/

private lemma not_sq_2_zmod {p : ℕ} (hp : Nat.Prime p)
    (h02 : (0 : ZMod p) ≠ 2) (hne1 : (2 : ZMod p) ^ ((p - 1) / 2) ≠ 1)
    (heven : 2 * ((p - 1) / 2) = p - 1) :
    ¬ IsSquare (2 : ZMod p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rintro ⟨x, hx⟩
  have hxne : x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hx; exact h02 hx.symm
  have hsq : x ^ 2 = (2 : ZMod p) := by linear_combination -hx
  have hpow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← hsq, ← pow_mul, heven]
    exact ZMod.pow_card_sub_one_eq_one hxne
  exact hne1 hpow

theorem necesidad_hipotesis_y_testigos_1181 :
    (IsSquare (0 : ZMod 73) ∧ IsSquare ((2 : ZMod 73) * 0)) ∧
    (IsSquare (1 : ZMod 73) ∧ IsSquare ((2 : ZMod 73) * 1)) ∧
    (¬ IsSquare (2 : ZMod 61) ∧ IsSquare ((2 : ZMod 61) * 2)) ∧
    (¬ IsSquare (2 : ZMod 109) ∧ IsSquare ((2 : ZMod 109) * 2)) := by
  have h61 : ¬ IsSquare (2 : ZMod 61) :=
    not_sq_2_zmod (by norm_num) (by decide) (by decide) (by norm_num)
  have h109 : ¬ IsSquare (2 : ZMod 109) :=
    not_sq_2_zmod (by norm_num) (by decide) (by decide) (by norm_num)
  refine ⟨⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩,
          ⟨⟨1, by norm_num⟩, ⟨32, by decide⟩⟩,
          ⟨h61, ⟨2, by norm_num⟩⟩,
          ⟨h109, ⟨2, by norm_num⟩⟩⟩

/-! ### Teorema Maestro del paquete #1181 -/

theorem teorema_1181_maestro :
    (∀ n : ZMod 73, ¬ IsSquare n → ¬ IsSquare ((2 : ZMod 73) * n)) ∧
    (∀ n : ZMod 73, IsSquare ((2 : ZMod 73) * n) ↔ IsSquare n) ∧
    (∀ G L0 N_star : ℕ, G ^ 2 + 8 * L0 ^ 2 = 289 * N_star →
      ¬ IsSquare (N_star : ZMod 73) → ¬ 73 ∣ G) ∧
    (IsSquare (1 : ZMod 73) ∧ IsSquare ((2 : ZMod 73) * 1)) :=
  ⟨no_2_mul_nsq_73,
   bicondicional_preservacion_cuadrados_mod73,
   puente_diofantino_N3_exclusion_73,
   necesidad_hipotesis_y_testigos_1181.2.1⟩

#print axioms no_2_mul_nsq_73
#print axioms orden_mersenne_y_raices_de_2_mod73
#print axioms bicondicional_preservacion_cuadrados_mod73
#print axioms generalizacion_campo_cuadrado_no_nulo
#print axioms familia_primos_1mod8_escalera
#print axioms puente_diofantino_N3_exclusion_73
#print axioms necesidad_hipotesis_y_testigos_1181
#print axioms teorema_1181_maestro

end MILO.Teorema1181
