/-
Skein triples whose ribbons, inside the model cube, follow the fibres of their annuli.
-/
import Canon.Skein.FramedLinks
import Canon.Skein.OrientedBalls

/-!
# Skein triples and the fibre clause

We work in a fixed chart of the model cube.  A framed link satisfies the clause when its part in
the cube consists of two pieces, each the image of a band `[t, t + d] × [0, 1]` in an annulus, and
the fibres at the ends of each band land on prescribed end segments.  The crossing and its two
smoothings each get their own version.
-/

namespace Canon.Skein

open Set Topology

namespace Kauffman

/-- The segment of half-width `1 / 8` about `(x₁, y₁, 0)`, in the direction of the second axis. -/
def endSeg (x₁ : ℝ) (y₁ : ℝ) :
    Set StandardBall := {v |
  (v.1 : ℝ) = x₁ ∧
    |(v.2.1 : ℝ) - y₁| ≤ 1 / 8 ∧
    (v.2.2 : ℝ) = 0}

/-- The end segment about `(-1, 1/2, 0)`. -/
def endNW : Set StandardBall :=
  endSeg (-1) (1 / 2)

/-- The end segment about `(1, 1/2, 0)`. -/
def endNE : Set StandardBall :=
  endSeg 1 (1 / 2)

/-- The end segment about `(-1, -1/2, 0)`. -/
def endSW : Set StandardBall :=
  endSeg (-1) (-1 / 2)

/-- The end segment about `(1, -1/2, 0)`. -/
def endSE : Set StandardBall :=
  endSeg 1 (-1 / 2)

/-- The upper strip of the crossing, which follows the line `y = x / 2`. -/
def overStrip : Set StandardBall := {v |
  |(v.2.1 : ℝ) - v.1 / 2| ≤ 1 / 8 ∧
    (v.2.2 : ℝ) = (1 - |(v.1 : ℝ)|) / 2}

/-- The lower strip of the crossing, which follows the line `y = -x / 2`. -/
def underStrip : Set StandardBall := {v |
  |(v.2.1 : ℝ) + v.1 / 2| ≤ 1 / 8 ∧
    (v.2.2 : ℝ) = -((1 - |(v.1 : ℝ)|) / 2)}

/-- The flat band of the `A⁻¹`-smoothing that follows the line `y = 1 / 2`. -/
def topBand : Set StandardBall :=
  {v | (v.2.2 : ℝ) = 0 ∧ |(v.2.1 : ℝ) - 1 / 2| ≤ 1 / 8}

/-- The flat band of the `A⁻¹`-smoothing that follows the line `y = -1 / 2`. -/
def bottomBand : Set StandardBall :=
  {v | (v.2.2 : ℝ) = 0 ∧ |(v.2.1 : ℝ) + 1 / 2| ≤ 1 / 8}

/-- What the `A`-smoothing has in the half `x ≤ 0` of the cube. -/
def leftCap : Set StandardBall :=
  aSmoothingRibbon ∩ {v | (v.1 : ℝ) ≤ 0}

/-- What the `A`-smoothing has in the half `0 ≤ x` of the cube. -/
def rightCap : Set StandardBall :=
  aSmoothingRibbon ∩ {v | 0 ≤ (v.1 : ℝ)}

end Kauffman

variable {X : Type*} [TopologicalSpace X]
variable {D : Set X}

/-- The fibre of the annulus numbered `c` over the point of the circle at angle `t`. -/
def arcFibre {N : ℕ} (c : Fin N) (t : ℝ) :
    Set (Fin N × Circle × unitInterval) :=
  {z | z.1 = c ∧ z.2.1 = Circle.exp t}

/-- All fibres of the annulus numbered `c` at angles in `[t, t + d]`, taken together. -/
def arcBand {N : ℕ} (c : Fin N) (t d : ℝ) :
    Set (Fin N × Circle × unitInterval) :=
  {z | z.1 = c ∧ z.2.1 ∈ Circle.exp '' Icc t (t + d)}

namespace FramedLink

variable (K : FramedLink X D) (χ : C(StandardBall, X))

/-- The band over the arc `[t, t + d]` of the annulus `c` of `K` has image `χ '' R`, and its two
end fibres have images `χ '' e` and `χ '' e'`, in one order or the other. -/
def BandOnto (c : Fin K.n) (t d : ℝ) (R e e' : Set StandardBall) : Prop :=
  (K.toFun '' arcBand c t d = χ '' R) ∧
    ((K.toFun '' arcFibre c t = χ '' e ∧ K.toFun '' arcFibre c (t + d) = χ '' e') ∨
      (K.toFun '' arcFibre c t = χ '' e' ∧ K.toFun '' arcFibre c (t + d) = χ '' e))

/-- The part of `K` in the range of `χ` is made of two disjoint bands, over arcs shorter than a
full turn.  One goes onto `P` with ends on `e` and `e'`, the other onto `Q` with ends on `f` and
`f'`. -/
def FibreClause (P e e' Q f f' : Set StandardBall) : Prop :=
  ∃ c₁ c₂ : Fin K.n, ∃ t₁ d₁ t₂ d₂ : ℝ,
    0 < d₁ ∧ d₁ < 2 * Real.pi ∧
    0 < d₂ ∧ d₂ < 2 * Real.pi ∧
    Disjoint (arcBand c₁ t₁ d₁) (arcBand c₂ t₂ d₂) ∧
    K.toFun ⁻¹' range χ = arcBand c₁ t₁ d₁ ∪ arcBand c₂ t₂ d₂ ∧
    K.BandOnto χ c₁ t₁ d₁ P e e' ∧ K.BandOnto χ c₂ t₂ d₂ Q f f'

/-- The link has a collar: its annuli are the middle level of an embedded family of widened annuli
multiplied by `[-1, 1]`. -/
def InteriorTame : Prop :=
  ∃ G : C(Fin K.n × Circle × TrackInterval × TrackInterval, X),
    IsEmbedding G ∧ ∀ (c : Fin K.n) (z : Circle) (h : unitInterval),
      G (c, z,
        ⟨(h : ℝ) - 1 / 2, by
          exact ⟨by linarith [unitInterval.nonneg h], by linarith [unitInterval.le_one h]⟩⟩,
        ⟨0, by refine ⟨?_, ?_⟩ <;> norm_num⟩) = K.toFun (c, z, h)

end FramedLink

/-- The three links of a skein relation satisfy the fibre clause in a common chart `χ`: `K` for the
strips of the crossing, `K₀` for the caps of the `A`-smoothing, and `K₁` for the bands of the
`A⁻¹`-smoothing. -/
def Kauffman.IsFibredTriple (χ : C(StandardBall, X))
    (K K₀ K₁ : FramedLink X D) : Prop :=
  K.FibreClause χ
      overStrip endSW endNE
      underStrip endNW endSE ∧
    K₀.FibreClause χ
      leftCap endSW endNW
      rightCap endSE endNE ∧
    K₁.FibreClause χ
      bottomBand endSW endSE
      topBand endNW endNE

end Canon.Skein
