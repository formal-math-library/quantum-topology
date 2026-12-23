/-
Homomorphisms of Kauffman bracket skein algebras induced by embeddings and by mapping classes of
surfaces.
-/
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Surface.MappingClassGroup

/-!
# Functoriality of the skein algebra of a surface

Let `f : F → F'` be an embedding of oriented surfaces. The thickened map `(x, t) ↦ (f x, t)`
carries framed links of `F × ℝ` to framed links of `F' × ℝ`. It respects isotopy, the skein
relations and stacking, so it induces a homomorphism of Kauffman bracket skein algebras. The
homomorphism of an orientation-preserving diffeomorphism is an isomorphism. Isotopic
diffeomorphisms have the same homomorphism, and so the mapping class group of a surface acts on its
skein algebra by automorphisms.

## Main definitions

* `Published2.SkeinAlgebra.map`: the homomorphism `f_*` of an embedding `f`.
* `Published2.SkeinAlgebra.mapEquiv`: the isomorphism `Φ_*` of a diffeomorphism `Φ`.
* `Published2.SkeinAlgebra.mappingClassAction`: the action of the mapping class group.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Published2.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'}

/-- The **homomorphism of skein algebras** `f_*` induced by an embedding `f : F → F'` of oriented
surfaces: the homomorphism of algebras that sends the class of a framed link `L` of `F × ℝ` to the
class of its image under the thickened map `(x, t) ↦ (f x, t)`.

See more: bullock-przytycki-multiplicative p.2
Convention: an embedding is a smooth injective map that preserves the orientations; the thickened surface is the product with the whole line, and `f_*` leaves the heights fixed. -/
def map {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (ho : o.Preserves o' f)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Skein.SkeinAlgebra o R A →ₐ[R] Skein.SkeinAlgebra o' R A :=
  Skein.SkeinAlgebra.mapAlgHom hf hinj ho

/-- The **isomorphism of skein algebras** `Φ_*` induced by an orientation-preserving diffeomorphism
`Φ : F → F'` of surfaces. It sends the class of a framed link to the class of its image under
`(x, t) ↦ (Φ x, t)`, and its inverse is induced by the inverse of `Φ`.

See more: bullock-przytycki-multiplicative p.2
See more: fkl-dimension-trace p.16
Convention: the thickened surface is the product with the whole line, and `Φ_*` leaves the heights fixed. -/
def mapEquiv (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (ho : o.Preserves o' Φ) (R : Type*) [CommRing R] (A : Rˣ) :
    Skein.SkeinAlgebra o R A ≃ₐ[R] Skein.SkeinAlgebra o' R A :=
  Skein.SkeinAlgebra.mapAlgEquiv Φ ho

variable (o)

/-- A member of the group of orientation-preserving diffeomorphisms acts on the skein algebra by
its induced isomorphism. -/
private def diffeoAction (R : Type*) [CommRing R] (A : Rˣ) :
    Surface.diffeoGroup o (∅ : Set F) →*
      (Skein.SkeinAlgebra o R A ≃ₐ[R] Skein.SkeinAlgebra o R A) where
  toFun f := mapEquiv ⟨(f : F ≃ₜ F).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
    Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩ f.2.1.1.2.2 R A
  map_one' := AlgEquiv.ext fun x => by
    change Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) R A
      (Prod.map id id) x = x
    rw [Prod.map_id, Skein.SkeinModule.map_id]
    rfl
  map_mul' f g := AlgEquiv.ext fun x => LinearMap.congr_fun
    (Skein.SkeinModule.map_prodMap_id_comp (Surface.contMDiff_of_mem_diffeoGroup f.2)
      (f : F ≃ₜ F).injective f.2.1.1.2.2 (Surface.contMDiff_of_mem_diffeoGroup g.2)
      (g : F ≃ₜ F).injective g.2.1.1.2.2) x

/-- The **action of the mapping class group on the skein algebra** of an oriented surface `F`: the
mapping class of an orientation-preserving diffeomorphism `f` acts by the automorphism `f_*`, which
sends the class of a framed link to the class of its image under `(x, t) ↦ (f x, t)`.

See more: fkl-dimension-trace p.16
Convention: punctures are no points of the surface; diffeomorphisms fix the boundary points. -/
def mappingClassAction (R : Type*) [CommRing R] (A : Rˣ) :
    Surface.Mod o (∅ : Set F) →* (Skein.SkeinAlgebra o R A ≃ₐ[R] Skein.SkeinAlgebra o R A) :=
  QuotientGroup.lift (Surface.smoothIsotopicToOne o ∅) (diffeoAction o R A) fun f hf => by
    obtain ⟨G, hG, hs, h0, h1⟩ := hf
    refine AlgEquiv.ext fun x => ?_
    have h := Skein.SkeinModule.map_prodMap_id_eq_of_family (R := R) (A := A) (o := o) (o' := o)
      (G := fun t => G t) hs (fun t _ => (G t).injective) (fun t _ => (hG t).1.1.2.2)
    rw [h0, h1] at h
    refine (LinearMap.congr_fun h x).trans ?_
    change Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) R A
      (Prod.map id id) x = x
    rw [Prod.map_id, Skein.SkeinModule.map_id]
    rfl

end Published2.SkeinAlgebra
