# Teorema #1181 de MILO — Invariancia de No-Residuación Cuadrática bajo el Factor $2$ en $\mathbb{Z}/73\mathbb{Z}$ (`no_2_mul_nsq_73`)

**Proyecto:** MILO — Cuadrados Mágicos de Cuadrados $3 \times 3$ (Nivel Triprimo $N_3$, Sección `8.83`)  
**Autor:** Guillermo Antonio Rojas Avilés — Honda, Tolima, Colombia ([https://cuadradosmagicos3x3.com/](https://cuadradosmagicos3x3.com/))  
**Identificador Lean 4:** `CuadradosMagicos3x3.Nivel3.Seccion8_83.no_2_mul_nsq_73`  
**Fuente en el proyecto:** `FORMAL_N3/EscaleraSuperiorYMod289_61_8_83.lean` (líneas 56–68)  
**Verificación formal:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar) + SymPy `1.14.0` (`ALL_OK`).

---

## Español

### Enunciado del Teorema #1181

Para todo $n \in \mathbb{Z}/73\mathbb{Z}$, si $n$ no es un cuadrado en $\mathbb{Z}/73\mathbb{Z}$, entonces $2n$ tampoco es un cuadrado en $\mathbb{Z}/73\mathbb{Z}$:

$$\forall n \in \mathbb{Z}/73\mathbb{Z}, \quad \neg\operatorname{IsSquare}(n) \implies \neg\operatorname{IsSquare}(2n).$$

### Motores estructurales certificados en este paquete

1. **Motor 1 (`orden_mersenne_y_raices_de_2_mod73`):** Certifica el orden de Mersenne $\operatorname{ord}_{73}(2) = 9$ ($2^9 - 1 = 511 = 7 \cdot 73$, $2^3 \neq 1$), la raíz $32 = 2^5$ y la caracterización completa $r^2 = 2 \iff r \in \{32, 41\}$ en $\mathbb{Z}/73\mathbb{Z}$.
2. **Motor 2 (`bicondicional_preservacion_cuadrados_mod73`):** Demuestra la equivalencia global $\operatorname{IsSquare}(2n) \iff \operatorname{IsSquare}(n)$ para los $73$ elementos de $\mathbb{Z}/73\mathbb{Z}$ (incluso $n = 0$).
3. **Motor 3 (`generalizacion_campo_cuadrado_no_nulo` y `familia_primos_1mod8_escalera`):** Generaliza el resultado a cualquier cuerpo conmutativo $K$ y cualquier cuadrado no nulo $c = r^2 \neq 0$, e instancia la invariancia en los seis primos $p \in \{17, 41, 73, 89, 97, 113\}$ ($p \equiv 1 \pmod 8$) de la escalera de $N_3$.
4. **Motor 4 (`puente_diofantino_N3_exclusion_73`):** Conecta `#1181` directamente con $G^2 + 8L_0^2 = 289N_*$ en $N_3$ (`c = 2`, $17 \mid m_G$), probando que $\neg\operatorname{IsSquare}(N_* \bmod 73) \implies 73 \nmid G$ **sin necesidad de asumir $\gcd(G, N_*) = 1$** (impulsando $d' \ge 97$ y $N_* \ge 56\,778\,956\,289$ en $m_0 = 9$).
5. **Motor 5 (`necesidad_hipotesis_y_testigos_1181`):** Testigos exactos de necesidad: $n = 0$ y $n = 1$ en $\mathbb{Z}/73\mathbb{Z}$, y $n = 2$ en $\mathbb{Z}/61\mathbb{Z}$ y $\mathbb{Z}/109\mathbb{Z}$ ($p \equiv 5 \pmod 8$).

### Delimitación honesta del alcance

El Teorema `#1181` cierra incondicionalmente la invariancia de los no cuadrados bajo el factor $2$ en $\mathbb{Z}/73\mathbb{Z}$ y excluye $73 \mid G$ en el sector $\neg\operatorname{IsSquare}(N_* \bmod 73)$ de la rama $c = 2$ ($17 \mid m_G$) de $N_3$. No cierra por sí solo la totalidad de $N_3$ ni resuelve el problema global $9/9$ para centros con $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #1181

For every $n \in \mathbb{Z}/73\mathbb{Z}$, if $n$ is not a square in $\mathbb{Z}/73\mathbb{Z}$, then $2n$ is not a square in $\mathbb{Z}/73\mathbb{Z}$.

### Highlights and Certified Structural Engines

- **Mersenne order & exact square roots:** Certifies $\operatorname{ord}_{73}(2) = 9$ ($2^9 - 1 = 7 \cdot 73$), $32 = 2^5$, and $r^2 = 2 \iff r \in \{32, 41\}$, yielding the global equivalence $\operatorname{IsSquare}(2n) \iff \operatorname{IsSquare}(n)$ across all of $\mathbb{Z}/73\mathbb{Z}$ (including $n = 0$).
- **Universal field theorem & $p \equiv 1 \pmod 8$ ladder:** Extends to any commutative field $K$ with $c = r^2 \neq 0$ and covers $\{17, 41, 73, 89, 97, 113\}$.
- **Coprimality-free Diophantine bridge to $N_3$:** Proves $G^2 + 8L_0^2 = 289N_* \wedge \neg\operatorname{IsSquare}(N_* \bmod 73) \implies 73 \nmid G$ (pushing $d' \ge 97$ and $N_* \ge 56\,778\,956\,289$ in $m_0 = 9$).
- **Sharpness witnesses & honest scope:** Certifies counterexamples for dropping $\neg\operatorname{IsSquare}(n)$ ($n = 0, 1$) or $p \equiv 1 \pmod 8$ ($p = 61, 109$). Does not by itself close all of $N_3$ or $9/9$ for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_1181.pdf` / `Articulo_Cientifico_Teorema_1181.tex`
2. `Demostracion_Completa_Teorema_1181.pdf` / `Demostracion_Completa_Teorema_1181.tex`
3. `README.md`
4. `Teorema1181No2MulNsq73.lean` (extracto fiel y autocontenido del Teorema `#1181`)
5. `Teorema1181No2MulNsq73Verificado.lean` (Motores 1–5 + `teorema_1181_maestro` + `#print axioms`)
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`
