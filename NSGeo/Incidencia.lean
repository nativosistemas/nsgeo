/-!
# Axiomas de incidencia de Hilbert (geometría plana)

Hilbert agrupa sus axiomas en cinco grupos: incidencia, orden, congruencia,
paralelas y continuidad. Este archivo formaliza el **grupo I (incidencia)**
para el plano: los axiomas I.1, I.2 y I.3.

Los términos primitivos son:
* `Punto`: un tipo cuyos elementos son los puntos.
* `Recta`: un tipo cuyos elementos son las rectas.
* `esta_en P ℓ`: la relación "el punto `P` está en la recta `ℓ`".

No se definen: cualquier modelo que cumpla los axiomas sirve.
-/

universe u v

namespace NSGeo

/-- Un plano de incidencia según Hilbert (grupo I, axiomas I.1–I.3).

`Recta` es un `outParam`: una vez conocido el tipo `Punto`, Lean busca la
instancia y deduce solo cuál es el tipo `Recta`. -/
class PlanoIncidencia (Punto : Type u) (Recta : outParam (Type v)) where
  /-- Relación primitiva: el punto `P` está en la recta `ℓ`. -/
  esta_en : Punto → Recta → Prop
  /-- **I.1** Por dos puntos distintos pasa al menos una recta. -/
  I1 : ∀ A B : Punto, A ≠ B → ∃ ℓ : Recta, esta_en A ℓ ∧ esta_en B ℓ
  /-- **I.2** Por dos puntos distintos pasa a lo sumo una recta. -/
  I2 : ∀ A B : Punto, A ≠ B → ∀ ℓ m : Recta,
    esta_en A ℓ → esta_en B ℓ → esta_en A m → esta_en B m → ℓ = m
  /-- **I.3a** Toda recta tiene al menos dos puntos distintos. -/
  I3a : ∀ ℓ : Recta, ∃ A B : Punto, A ≠ B ∧ esta_en A ℓ ∧ esta_en B ℓ
  /-- **I.3b** Existen tres puntos que no están en una misma recta. -/
  I3b : ∃ A B C : Punto, ¬ ∃ ℓ : Recta, esta_en A ℓ ∧ esta_en B ℓ ∧ esta_en C ℓ

open PlanoIncidencia

-- A partir de aquí trabajamos en un plano de incidencia cualquiera.
variable {Punto : Type u} {Recta : Type v} [PlanoIncidencia Punto Recta]

/-- Tres puntos están alineados si existe una recta que los contiene. -/
def Alineados (A B C : Punto) : Prop :=
  ∃ ℓ : Recta, esta_en A ℓ ∧ esta_en B ℓ ∧ esta_en C ℓ

/-- **Teorema.** Dos rectas distintas tienen a lo sumo un punto en común:
si `A` y `B` están en ambas, entonces `A = B`. -/
theorem punto_comun_unico {ℓ m : Recta} (h : ℓ ≠ m)
    {A B : Punto} (hAℓ : esta_en A ℓ) (hAm : esta_en A m)
    (hBℓ : esta_en B ℓ) (hBm : esta_en B m) : A = B := by
  -- Por el absurdo: suponemos `A ≠ B`.
  apply Classical.byContradiction
  intro hAB
  -- Por I.2, `ℓ` y `m` serían la misma recta. Eso contradice `h`.
  exact h (I2 A B hAB ℓ m hAℓ hBℓ hAm hBm)

/-- **Teorema.** Para toda recta existe un punto que no está en ella. -/
theorem existe_punto_fuera (ℓ : Recta) : ∃ P : Punto, ¬ esta_en P ℓ := by
  -- I.3b nos da tres puntos no alineados.
  obtain ⟨A, B, C, hABC⟩ := I3b (Punto := Punto)
  -- Por el absurdo: suponemos que todos los puntos están en `ℓ`.
  apply Classical.byContradiction
  intro hno
  have todos : ∀ P : Punto, esta_en P ℓ := fun P =>
    Classical.byContradiction fun hP => hno ⟨P, hP⟩
  -- Entonces `A`, `B` y `C` estarían en `ℓ`. Eso contradice I.3b.
  exact hABC ⟨ℓ, todos A, todos B, todos C⟩

end NSGeo
