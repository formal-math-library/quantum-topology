import Canon.Skein.Link.Framed
import Canon.Skein.Module.Relation


noncomputable section

open Set unitInterval Real
open scoped Manifold

/-- The middle point of the unit interval. -/
abbrev SkeinCube.middle : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The cube as a chart at angle `0` of the middle half of the standard tube `S¹ × I × I`: its
axes follow, in this order, the circle, the band and the height.

See more: przytycki-fundamentals-kbsm p.5
See more: przytycki-skein-modules-handbook p.22
See more: przytycki-fundamentals-kbsm p.4 -/
def SkeinCube.annulusChart : C(SkeinCube, Circle × I × I) :=
  ⟨fun p => (Circle.exp (p.1.1 / 4),
    ⟨(2 + p.1.2.1) / 4, by
      obtain ⟨⟨-, h, -⟩, -, h', -⟩ := p.2
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h h'
      constructor <;> linarith⟩,
    ⟨(2 + p.1.2.2) / 4, by
      obtain ⟨⟨-, -, h⟩, -, -, h'⟩ := p.2
      simp only [Prod.snd_neg, Prod.snd_one] at h h'; constructor <;> linarith⟩),
    by fun_prop⟩

/-- The band at angle `z` of a tube with one full twist: the middle segment of the square, turned
about the core by `z`, from the band's axis towards the height.

See more: przytycki-fundamentals-kbsm p.5
See more: przytycki-skein-modules-handbook p.22
See more: przytycki-fundamentals-kbsm p.4 -/
def ribbonTurn (z : Circle) (s : I) : I × I :=
  have h (w : ℝ) (hw : |w| ≤ 1) : |((s : ℝ) - 1 / 2) / 2 * w| ≤ 1 / 4 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans
      (by rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2])
  have hr := abs_le.1 (h _ ((Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le))
  have hi := abs_le.1 (h _ ((Complex.abs_im_le_norm (z : ℂ)).trans (Circle.norm_coe z).le))
  (⟨1 / 2 + ((s : ℝ) - 1 / 2) / 2 * (z : ℂ).re, by constructor <;> linarith [hr.1, hr.2]⟩,
    ⟨1 / 2 + ((s : ℝ) - 1 / 2) / 2 * (z : ℂ).im, by constructor <;> linarith [hi.1, hi.2]⟩)

namespace FramedLink

variable {M : Type*} [TopologicalSpace M]

/-- `L'` is `L` with one positive full twist added to the framing of one component: the band of
that component turns once about the core, in the sense fixed by the orientation, and all other
components stay.

See more: przytycki-fundamentals-kbsm p.5
See more: przytycki-skein-modules-handbook p.22
See more: przytycki-fundamentals-kbsm p.4
Convention: a relation between representatives, used up to isotopy: the twisted component of `L` is parametrised positively near angle 0 (every link has one, reversing the height moving no band); `L'` is the twist itself. -/
def IsPositiveTwist {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [ChartedSpace HM M] [IsManifold IM ((⊤ : ℕ∞) : WithTop ℕ∞) M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ EM = 3)] (o : ManifoldOrientation IM M) (L L' : FramedLink M) :
    Prop :=
  ∃ (e : L.ι ≃ L'.ι) (k : L.ι), (∃ β ∈ SkeinCube.orientedCharts o,
      (L.toFun k).comp SkeinCube.annulusChart ∈ isotopicBalls M β) ∧
    (∀ j, j ≠ k → L'.toFun (e j) = L.toFun j) ∧
    ∀ θ s, L'.toFun (e k) (θ, band s, SkeinCube.middle) = L.toFun k (θ, ribbonTurn θ s)

end FramedLink
