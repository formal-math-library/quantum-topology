/-
The grading of the category of graded vector spaces that belongs to a homomorphism of groups.
-/
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Published.VecG.SupportedOn
import Canon.TensorCat.Graded

/-!
# The grading of `Vec_G^ω` by a homomorphism

The tensor category `Vec_G^ω` of a group `G` is graded by `G` itself, and a homomorphism
`φ : G →* Z` turns this into a grading by `Z`: a graded vector space has degree `z` when `φ`
sends all its degrees to `z`.

## Main definition

* `Published.VecG.gradingOfHom φ`: the grading of `TensorCat.VecG k ω` by `Z` that belongs to
  `φ`. Its component of degree `z` is the class `supportedOn (φ ⁻¹' {z})`.
-/

namespace Published.VecG

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.VecG

universe u v w

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {Z : Type w} [Group Z]

/-- The tensor product of graded vector spaces supported on the fibres of a homomorphism over `z`
and over `w` is supported on the fibre over `z * w`. -/
theorem supportedOn_fibre_tensor (φ : G →* Z) {z w : Z} {X Y : VecG k ω}
    (hX : supportedOn (φ ⁻¹' {z}) X) (hY : supportedOn (φ ⁻¹' {w}) Y) :
    supportedOn (φ ⁻¹' {z * w}) (X ⊗ Y) := fun p => by
  have h : φ (X.deg p.1) * φ (Y.deg p.2) = z * w := congrArg₂ (· * ·) (hX p.1) (hY p.2)
  rwa [← map_mul] at h

/-- There is no non-zero morphism between graded vector spaces supported on different fibres. -/
theorem eq_zero_of_supportedOn_fibre (φ : G →* Z) {z w : Z} (hzw : z ≠ w) {X Y : VecG k ω}
    (hX : supportedOn (φ ⁻¹' {z}) X) (hY : supportedOn (φ ⁻¹' {w}) Y) (f : X ⟶ Y) : f = 0 :=
  hom_ext fun i j => mat_eq_zero f fun h => hzw <| by
    have h1 : φ (X.deg i) = z := hX i
    have h2 : φ (Y.deg j) = w := hY j
    rw [← h1, ← h2, h]

/-- Every graded vector space is a finite direct sum of lines, and each of them is supported on a
fibre. -/
theorem exists_decomposition_supportedOn_fibre (φ : G →* Z) (X : VecG k ω) :
    ∃ (n : ℕ) (z : Fin n → Z) (Y : Fin n → VecG k ω) (b : Bicone Y),
      (∀ i, supportedOn (φ ⁻¹' {z i}) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  ⟨Fintype.card X.ι, fun t => φ (X.deg ((Fintype.equivFin X.ι).symm t)), _,
    (decompBicone X).whisker (Fintype.equivFin X.ι).symm, fun _ _ => rfl,
    ⟨(Bicone.whiskerIsBilimitIff (decompBicone X) (Fintype.equivFin X.ι).symm).2
      (decompIsBilimit X)⟩, ⟨Iso.refl _⟩⟩

/-- Over a ring other than the zero ring, a direct sum of graded vector spaces supported on `S` is
supported on `S`. -/
theorem supportedOn_of_isBilimit [Nontrivial k] (S : Set G) {n : ℕ} {Y : Fin n → VecG k ω}
    (b : Bicone Y) (hb : b.IsBilimit) (hY : ∀ i, supportedOn S (Y i)) : supportedOn S b.pt := by
  intro j
  by_contra hj
  have h1 : ∀ i, incl b.pt j ≫ b.π i = 0 := fun i =>
    hom_ext fun u a => mat_eq_zero (incl b.pt j ≫ b.π i) fun h => hj (by
      change b.pt.deg j = (Y i).deg a at h
      exact h ▸ hY i a)
  have h2 : incl b.pt j = 0 := by
    rw [← Category.comp_id (incl b.pt j), ← IsBilimit.total hb, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, h1, zero_comp]
  exact id_single_ne_zero (b.pt.deg j) (by rw [← incl_proj, h2, zero_comp])

/-- The grading of the tensor category `Vec_G^ω` by a group `Z` that belongs to a homomorphism
`φ : G →* Z`: a graded vector space is homogeneous of degree `z` when it is supported on the fibre
of `φ` over `z`, that is, when `φ` sends the degrees of all its basis vectors to `z`. In
particular the line `δ_g` has degree `φ g`. For `Z = G` and the identity this is the grading of
`Vec_G^ω` by `G`, and the grading by `Z` is its push-forward along `φ`.

Convention: `k` is any commutative ring other than the zero ring, of which fields are a special case.

See more: dgno-braided-fusion-i p.7; egno-tensor-categories p.49; egno-tensor-categories p.101 -/
def gradingOfHom [Nontrivial k] (φ : G →* Z) : Grading Z (VecG k ω) where
  component z := supportedOn (φ ⁻¹' {z})
  tensor_mem := supportedOn_fibre_tensor φ
  eq_zero_of_ne := eq_zero_of_supportedOn_fibre φ
  unit_mem := fun _ => map_one φ
  exists_decomposition := exists_decomposition_supportedOn_fibre φ
  biproduct_mem _ _ _ := supportedOn_of_isBilimit _
  isClosedUnderIsomorphisms :=
    GradedFamily.isClosedUnderIsomorphisms _ fun _ _ _ => supportedOn_of_isBilimit _
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ (fun _ _ _ => supportedOn_of_isBilimit _)
      (eq_zero_of_supportedOn_fibre φ) (exists_decomposition_supportedOn_fibre φ)
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ (fun _ _ _ => supportedOn_of_isBilimit _)
      (eq_zero_of_supportedOn_fibre φ) (exists_decomposition_supportedOn_fibre φ)
  monoidalPreadditive := inferInstance

end Published.VecG
