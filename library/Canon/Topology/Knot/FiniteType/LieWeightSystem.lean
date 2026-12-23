import Canon.Topology.Knot.FiniteType.Singular
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Canon.Skein.FiniteType.Basic
import Canon.Topology.Knot.Polynomial.Homfly
import Canon.Topology.Knot.Polynomial.Existence.Values
import Mathlib.Algebra.Polynomial.AlgebraMap


noncomputable section

open LaurentPolynomial PowerSeries unitInterval
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace LaurentPolynomial

open Classical in
def coloredJonesExpansionCoeff (J : ℕ → ℤ[T;T⁻¹]) (n j : ℕ) : ℚ :=
  if h : ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      ∀ k : ℕ, 0 < k → (k : ℚ) * P.eval (k : ℚ) = PowerSeries.coeff n (expSubst (-1 / 4) (J k))
  then h.choose.coeff j else 0

def melvinMortonSeries (J : ℕ → ℤ[T;T⁻¹]) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coloredJonesExpansionCoeff J n n

end LaurentPolynomial

namespace FramedLink

variable (L : FramedLink (ℝ × ℝ × ℝ)) [Unique L.ι]
  (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
    euclideanChart ∈ SkeinCube.orientedCharts o})
  (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)})

def coloredJonesExpansionCoeff (n j : ℕ) : ℚ :=
  LaurentPolynomial.coloredJonesExpansionCoeff (fun k => L.coloredJones o fr fun _ => k) n j

def melvinMorton : ℚ⟦X⟧ :=
  LaurentPolynomial.melvinMortonSeries fun k => L.coloredJones o fr fun _ => k

end FramedLink

namespace FramedLinkClass

variable (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

open Classical in
def symbol (v : FramedLinkClass (ℝ × ℝ × ℝ) → ℂ) (n : ℕ) : vassilievFiltration o n →ₗ[ℂ] ℂ :=
  if vassilievFiltration o (n + 1) ≤ LinearMap.ker (Finsupp.linearCombination ℂ v) then
    Finsupp.linearCombination ℂ v ∘ₗ (vassilievFiltration o n).subtype
  else 0

def seriesSymbol (F : FramedLinkClass (ℝ × ℝ × ℝ) → ℚ⟦X⟧) (n : ℕ) :
    vassilievFiltration o n →ₗ[ℂ] ℂ :=
  symbol o (fun c => ((PowerSeries.coeff n (F c) : ℚ) : ℂ)) n

open Classical in
def coloredJonesExpansionCoeff (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
    euclideanChart ∈ SkeinCube.orientedCharts o})
    (n j : ℕ) (c : FramedLinkClass (ℝ × ℝ × ℝ)) : ℚ :=
  if h : ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (_ : Unique L.ι)
      (_ : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}), Quot.mk _ L = c then
    letI := h.choose_spec.choose
    h.choose.coloredJonesExpansionCoeff o h.choose_spec.choose_spec.choose n j
  else 0

open Classical in
def melvinMorton (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
    euclideanChart ∈ SkeinCube.orientedCharts o})
    (c : FramedLinkClass (ℝ × ℝ × ℝ)) : ℚ⟦X⟧ :=
  if h : ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (_ : Unique L.ι)
      (_ : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}), Quot.mk _ L = c then
    letI := h.choose_spec.choose
    h.choose.melvinMorton o h.choose_spec.choose_spec.choose
  else 0

def melvinMortonSymbol (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
    euclideanChart ∈ SkeinCube.orientedCharts o})
    (n : ℕ) : vassilievFiltration o.1 n →ₗ[ℂ] ℂ :=
  seriesSymbol o.1 (melvinMorton o) n

end FramedLinkClass

namespace Khovanov

def alexanderConwaySkeinCoeff (c : ℚ) : ℚ⟦X⟧ := rescale (c / 2) (exp ℚ) - rescale (-c / 2) (exp ℚ)

def alexanderConwayUnknot (c : ℚ) : ℚ⟦X⟧ :=
  (PowerSeries.mk fun n => if Even n then (c / 2) ^ n / ((n + 1).factorial : ℚ) else 0)⁻¹

/-- The normalised Alexander–Conway series of a plane diagram: its Conway polynomial (value `1` on
the unknot) with the skein coefficient `e^{ch/2} - e^{-ch/2}` put for the variable, scaled by the
value `ch / (e^{ch/2} - e^{-ch/2})` of the unknot. -/
def PlaneDiagram.normalizedAlexanderConway (c : ℚ) (D : PlaneDiagram) : ℚ⟦X⟧ :=
  alexanderConwayUnknot c *
    Polynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) (alexanderConwaySkeinCoeff c)
      (Code.Params.wval (Code.conwayParams (Polynomial ℤ) Polynomial.X).value 1 (ocode D))

end Khovanov

namespace FramedLinkClass

open Classical in
def ofKnotDiagram {α : Type*} [Zero α] (f : Khovanov.PlaneDiagram → α)
    (x : FramedLinkClass (ℝ × ℝ × ℝ)) : α :=
  if h : ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (D : Khovanov.PlaneDiagram), Quot.mk _ L = x ∧
      Fintype.card L.ι = 1 ∧ D.n = 1 ∧ {p | ∃ k θ, L.toFun k (θ, ½, ½) = p} =
        {p | ∃ i t, ((D.toFun i t).1.1, (D.toFun i t).1.2, (D.toFun i t).2) = p}
  then f h.choose_spec.choose else 0

def alexanderConway (c : ℚ) : FramedLinkClass (ℝ × ℝ × ℝ) → ℚ⟦X⟧ :=
  ofKnotDiagram (Khovanov.PlaneDiagram.normalizedAlexanderConway c)

def alexanderConwaySymbol (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) (n : ℕ) :
    vassilievFiltration o n →ₗ[ℂ] ℂ :=
  seriesSymbol o (alexanderConway 1) n

end FramedLinkClass
