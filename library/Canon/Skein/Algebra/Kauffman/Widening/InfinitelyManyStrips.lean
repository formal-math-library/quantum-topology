import Canon.Skein.Algebra.Kauffman
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Int

noncomputable section

open Set
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace KauffmanInfiniteStrips

open Kauffman

/-- The model vector space `ℂ` of the strips and of the plane has real dimension `2`.

See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem fact_finrank_complex : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

attribute [local instance] fact_finrank_complex

/-- The open subset `{z ∈ ℂ | Re z ∉ ℤ}` of `ℂ`: the strips `n < Re z < n + 1`, `n ∈ ℤ`.

See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def stripsOpens : TopologicalSpace.Opens ℂ :=
  ⟨Complex.re ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ,
    Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage Complex.continuous_re⟩

/-- The surface of strips `{z ∈ ℂ | Re z ∉ ℤ}`, with Mathlib's smooth structure of an open
subset of `ℂ`: a smooth, second countable surface without boundary, not of finite type.

See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
abbrev Strips : Type := stripsOpens

/-- The orientation of the thickened strips `S × (-1,1)`: the orientation of the model vector
space `ℂ × ℝ` given by Mathlib's chosen basis, read in the one chart (the inclusion).
See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def stripsOrientation : ManifoldOrientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (Strips × 𝕀) :=
  ManifoldOrientation.ofSingleChart (fun _ _ => rfl) (Module.finBasis ℝ (ℂ × ℝ)).orientation

/-- The point `n + 1/2` of the strips, in the strip `n < Re z < n + 1`.

See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def stripPoint (n : ℤ) : Strips :=
  ⟨⟨(n : ℝ) + 1 / 2, 0⟩, by
    rintro ⟨m, hm⟩
    have h : (((2 * (m - n) : ℤ)) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      have hm' : (m : ℝ) = (n : ℝ) + 1 / 2 := hm
      linarith
    have := Int.cast_injective h
    omega⟩

/-- The instance: the declarations admit the surface of strips. In `K_{-1}(S)` over `ℤ` the class
of the empty link is the unit.
See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem stripsAlgebra_of_empty :
    SkeinAlgebra.of Strips stripsOrientation ℤ (-1) (FramedLink.empty (Strips × 𝕀)) = 1 :=
  (RingQuot.mkAlgHom_rel ℤ (s := stackRel Strips stripsOrientation ℤ (-1))
    (Or.inr (Or.inl ⟨_, eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => Empty.elim k, rfl, rfl⟩))).trans
    (map_one _)

/-- The source's hypothesis fails of the strips: they have infinitely many connected components
(the points `n + 1/2`, `n ∈ ℤ`, lie in pairwise different ones), so the surface is not of finite
type and is not the interior of a compact surface, each of which has finitely many components.
See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem infinite_connectedComponents_strips : Infinite (ConnectedComponents Strips) := by
  have hf : Continuous fun z : Strips => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have key : ∀ m n : ℤ, m < n → stripPoint n ∉ connectedComponent (stripPoint m) := by
    intro m n hmn hn
    have hC := (isPreconnected_connectedComponent (x := stripPoint m)).image _ hf.continuousOn
    have hsub := hC.Icc_subset (mem_image_of_mem _ mem_connectedComponent)
      (mem_image_of_mem _ hn)
    have hmn' : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmn
    obtain ⟨z, -, hz⟩ := hsub (show ((m : ℝ) + 1) ∈ Icc ((m : ℝ) + 1 / 2) ((n : ℝ) + 1 / 2) from
      ⟨by linarith, by linarith⟩)
    exact z.2 ⟨m + 1, by push_cast; exact hz.symm⟩
  refine Infinite.of_injective (fun n : ℤ => (stripPoint n : ConnectedComponents Strips)) ?_
  intro m n h
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact absurd (ConnectedComponents.coe_eq_coe'.1 h.symm) (key m n hlt)
  · exact heq
  · exact absurd (ConnectedComponents.coe_eq_coe'.1 h) (key n m hgt)

/-- The strips are not compact (their real parts are unbounded), so the reading ⸤`Σ` compact⸥
of the print fails of them at once.
See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem not_compactSpace_strips : ¬ CompactSpace Strips := by
  intro hc
  have hf : Continuous fun z : Strips => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  obtain ⟨b, hb⟩ := (isCompact_range hf).bddAbove
  have h := hb ⟨stripPoint ⌈b⌉, rfl⟩
  have hc' : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
  change (⌈b⌉ : ℝ) + 1 / 2 ≤ b at h
  linarith

/-- The orientation of the thickened plane `ℂ × (-1,1)`: the orientation of `ℂ × ℝ` given by
Mathlib's chosen basis, read in the one chart (the identity).

See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
def planeOrientation : ManifoldOrientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × 𝕀) :=
  ManifoldOrientation.ofSingleChart (fun _ _ => rfl) (Module.finBasis ℝ (ℂ × ℝ)).orientation

/-- The plane `ℂ` is connected (Mathlib's instance, restated). That it is of finite type and the
interior of a closed disc is not shown here.
See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem plane_connected : ConnectedSpace ℂ := inferInstance

/-- The printed case given back, on the side of the algebra: the declarations admit the plane
`ℂ` (the disc case of the print), and in `K_{-1}(ℂ)` over `ℤ` the empty link is the unit.
See more: Julien Korinman, Stated skein algebras and their representations, §1, pdf p. 2.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem planeAlgebra_of_empty :
    SkeinAlgebra.of ℂ planeOrientation ℤ (-1) (FramedLink.empty (ℂ × 𝕀)) = 1 :=
  (RingQuot.mkAlgHom_rel ℤ (s := stackRel ℂ planeOrientation ℤ (-1))
    (Or.inr (Or.inl ⟨_, eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => Empty.elim k, rfl, rfl⟩))).trans
    (map_one _)

end KauffmanInfiniteStrips
