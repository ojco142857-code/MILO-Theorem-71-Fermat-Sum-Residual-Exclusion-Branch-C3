# Teorema #71 de MILO — Exclusión residual en la rama c = 3 mediante el teorema de Fermat del número congruente 1

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador formal / Formal identifier:** `CuadradosMagicos3x3.Nivel3.exclusion_residual_suma_fermat_c3`  
**Fuente en MILO / MILO source:** `FORMAL_N3/AuditoriaRamaC3_Seccion6_10.lean` (Sección 6.10, L6–L28)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar) + SymPy exacto.

---

## Resumen en Español

En el problema del cuadrado mágico $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, distintos y primitivos, con las ocho sumas mágicas iguales), los niveles $N_1$ ($\omega(E) = 1$) y $N_2$ ($\omega(E) = 2$) están cerrados en MILO. En el nivel $N_3$ ($\omega(E) = 3$), el análisis de la rama $c = 3$ (Sección 6.10) conduce al sistema racional acoplado $T^2 + K^2 = W^2$ y $W^2 + K^2 = Z^2$.

### Enunciado del Teorema #71

Sean $T, K, W, Z \in \mathbb{Q}$ tales que $T^2 + K^2 = W^2$, $W^2 + K^2 = Z^2$, $T \neq 0$ y $K \neq 0$. Bajo el teorema diofántico de Fermat sobre progresiones aritméticas de tres cuadrados racionales con diferencia cuadrada no nula ($b^2 - a^2 = d^2$, $c^2 - b^2 = d^2$, $a \neq 0$, $d \neq 0$), el sistema no admite solución (`False`).

### Cuatro motores estructurales certificados

1. **Motor 1 (`motor1_triangulo_area_cuadrada_y_cuartica_fermat_71`):** equivalencia algebraica exacta con el triángulo rectángulo racional de área cuadrada $(Z - T)^2 + (Z + T)^2 = (2 W)^2$, $\frac{1}{2}(Z - T)(Z + T) = K^2$, y la cuártica de Fermat $Z^4 - T^4 = (2 K W)^2$.
2. **Motor 2 (`motor2_curva_eliptica_congruente_E1_71`):** inmersión exacta en la curva elíptica del número congruente $1$, $E_1 : y^2 = x^3 - x$, mediante $x = (W/K)^2$ e $y = W T Z / K^3$ con $y \neq 0$ (punto racional fuera de la $2$-torsión).
3. **Motor 3 (`motor3_cierre_caso_borde_T_cero_71`):** extensión incondicional al caso borde $T = 0$, $K \neq 0$ en $\mathbb{Q}$ sin invocar la hipótesis de Fermat, probando $(Z/K)^2 \neq 2$ mediante descenso $2$-ádico elemental en $\mathbb{N}$ y $\mathbb{Q}$.
4. **Motor 4 (`motor4_necesidad_hipotesis_K_y_segundo_eje_71`):** testigos exactos que demuestran la necesidad estricta de $K \neq 0$ (`(1, 0, 1, 1)`) y del acoplamiento simultáneo con el cuarto eje (terna pitagórica `(3, 4, 5)` donde $5^2 + 4^2 = 41 \neq z^2$ para todo $z \in \mathbb{Z}$).

### Delimitación honesta del alcance

El Teorema #71 y sus motores cierran incondicionalmente el sistema residual $T^2 + K^2 = W^2$, $W^2 + K^2 = Z^2$ en $\mathbb{Q}$ para todo $K \neq 0$ (incluyendo $T = 0$ por descenso $2$-ádico y $T \neq 0$ por Fermat). No cierran por sí solos las demás ramas de $N_3$, ni el cierre global de $N_3$, ni el problema general $9/9$ con $\omega(E) \ge 4$.

---

## English Summary

In the strictly positive $3\times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, nine distinct primitive squares with all eight magic sums equal), levels $N_1$ ($\omega(E) = 1$) and $N_2$ ($\omega(E) = 2$) are closed in MILO. At level $N_3$ ($\omega(E) = 3$, branch $c = 3$, Section 6.10), **Theorem #71** (`exclusion_residual_suma_fermat_c3`) reduces the coupled rational system $T^2 + K^2 = W^2$, $W^2 + K^2 = Z^2$ ($T \neq 0$, $K \neq 0$) to Fermat's congruent-number-1 obstruction (no three rational squares in arithmetic progression with nonzero square common difference).

The verified package adds four formally certified structural engines in Lean 4.36.0 + Mathlib: the exact bridge to a rational right triangle of square area $K^2$ and Fermat's quartic $Z^4 - T^4 = (2KW)^2$; the exact embedding into the elliptic curve $E_1 : y^2 = x^3 - x$ with $y \neq 0$; an unconditional 2-adic descent closing the boundary case $T = 0, K \neq 0$ in $\mathbb{Q}$; and exact witnesses proving the strict necessity of $K \neq 0$ and the fourth-axis coupling.

---

## Contenido del paquete (12 archivos canónicos)

| Archivo | Descripción |
|---|---|
| `Articulo_Cientifico_Teorema_71.pdf` / `.tex` | Artículo científico autocontenido (A4, márgenes 2.5 cm, `ALL_OK=True`). |
| `Demostracion_Completa_Teorema_71.pdf` / `.tex` | Demostración completa paso a paso (A4, márgenes 2.5 cm, `ALL_OK=True`). |
| `Teorema71ExclusionFermatC3.lean` | Extracto puro del Teorema #71 (`0 sorry`, axiomas estándar). |
| `Teorema71ExclusionFermatC3Verificado.lean` | Módulo Lake con los 4 motores estructurales y Teorema Maestro. |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen de certificación formal Lean 4 + SymPy + MiKTeX. |
| `verificacion_lean_registro.txt` | Registro íntegro de compilación serial en Lean 4.36.0. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake para Lean 4.36.0 + Mathlib. |
| `README.md` | Documentación científica bilingüe (Español / English). |
