import Canon.Topology.ThreeManifold.HomologySphere.OhtsukiSeries


noncomputable section

open Polynomial Set
open scoped Manifold

namespace UnifiedWRTInvariant

variable {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (J : UnifiedWRTInvariant o)

def lawrenceZagierUnified (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible}) : HabiroRing :=
  toCyclotomicCompletion ℤ (X * (X - 1)) * J.toFun L

def lawrenceZagierB (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible}) : HabiroRing :=
  1 - J.lawrenceZagierUnified L

end UnifiedWRTInvariant

namespace FramedLink

def lawrenceZagierWRT (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
        (Λ : {Λ // (L.1.sublink univ).IsLinkingMatrix Λ})
    (ζ : CommGroup.torsion ℂˣ)
    (A : {A : ℂˣ // A ^ 4 = (ζ : ℂˣ) ∧ IsPrimitiveRoot (A : ℂ) (4 * orderOf (ζ : ℂˣ))}) : ℂ :=
  ((ζ : ℂˣ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) * L.1.sl2WRT o Λ ζ A

end FramedLink
