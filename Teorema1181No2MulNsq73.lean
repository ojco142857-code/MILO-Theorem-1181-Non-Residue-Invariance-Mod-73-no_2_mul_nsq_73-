import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace CuadradosMagicos3x3.Nivel3.Seccion8_83

/-- Extracto fiel del Teorema #1181 del Índice Maestro de MILO
    (`FORMAL_N3/EscaleraSuperiorYMod289_61_8_83.lean`, líneas 56–68, Sección `8.83`):
    en `ZMod 73`, si `n` no es cuadrado, entonces `2 * n` tampoco es cuadrado. -/
theorem no_2_mul_nsq_73 (n : ZMod 73) (h : ¬ IsSquare n) :
    ¬ IsSquare ((2 : ZMod 73) * n) := by
  have h32 : (32 : ZMod 73) ≠ 0 := by decide
  have hsq32 : (32 : ZMod 73) ^ 2 = 2 := by decide
  have h2ne : (2 : ZMod 73) ≠ 0 := by decide
  have : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  rintro ⟨y, hy⟩
  apply h
  refine ⟨y * (32 : ZMod 73)⁻¹, ?_⟩
  have : (y * (32 : ZMod 73)⁻¹) * (y * (32 : ZMod 73)⁻¹) = (y * y) * ((32 : ZMod 73) ^ 2)⁻¹ := by
    field_simp [h32]
  rw [this, ← hy, hsq32]
  field_simp [h2ne]

#print axioms no_2_mul_nsq_73

end CuadradosMagicos3x3.Nivel3.Seccion8_83
