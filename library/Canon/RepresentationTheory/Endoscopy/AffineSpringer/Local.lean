import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer
import Canon.RepresentationTheory.Endoscopy.AffineSpringer
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

noncomputable section

universe u

open CategoryTheory Limits Opposite WithConv HopfAlgebra
open scoped TensorProduct

namespace AlgebraicGeometry

variable (kv : Type u) [CommRing kv]

/-- The formal disc `X_v = Spec O_v`, `O_v = k_v[[ϖ]]` for the chosen uniformiser `ϖ`.
See more: ngo-lemme-fondamental, §3, unnumbered (introductory notations).
Catalogue: nt-not-formal-disc-punctured-formal-disc-of-a-local-field. -/
abbrev formalDisc : Scheme.{u} := Spec (CommRingCat.of (PowerSeries kv))

/-- The punctured formal disc `X•_v = Spec F_v`, `F_v = k_v((ϖ))`.
See more: ngo-lemme-fondamental, §3, unnumbered (introductory notations).
Catalogue: nt-not-formal-disc-punctured-formal-disc-of-a-local-field. -/
abbrev puncturedFormalDisc : Scheme.{u} := Spec (CommRingCat.of (LaurentSeries kv))

/-- `X̄_v = Spec Ō_v`, `Ō_v = O_v ⊗̂_k k̄ = (k_v ⊗_k k̄)[[ϖ]]`: one component `X̄_v̄` per embedding
`v̄ : k_v → k̄` (a point of `Spec (k_v ⊗_k k̄)`).
See more: ngo-lemme-fondamental, §3, unnumbered (introductory notations).
Catalogue: nt-not-formal-disc-punctured-formal-disc-of-a-local-field. -/
abbrev geometricFormalDisc (k kbar : Type u) [CommRing k] [CommRing kbar] [Algebra k kv]
    [Algebra k kbar] : Scheme.{u} := formalDisc (kv ⊗[k] kbar)

namespace Scheme

variable {kv} {c t : Scheme.{u}} (π : t ⟶ c) (a : formalDisc kv ⟶ c)

/-- The cameral cover `X̃_{a,v} = X_v ×_{a, c, π} t → X_v` of `a : X_v → c` (`a ∈ c(O_v)`).
See more: ngo-lemme-fondamental, §3.5, pp. 43-44, prose.
Catalogue: nt-con-cameral-cover. -/
abbrev localCameralCover : Over (formalDisc kv) := cameralCover π a

/-- The action of `w ∈ W` on `X̃_{a,v}` over `X_v`, `id ×_c ρ(w)`, from `ρ : W → End(t)` over `c`.
See more: ngo-lemme-fondamental, §3.5, pp. 43-44, prose.
Catalogue: nt-con-cameral-cover. -/
def localCameralCover.weylAct {W : Type*} [Monoid W] (ρ : W →* End t)
    (hρ : ∀ w, (ρ w : t ⟶ t) ≫ π = π) (w : W) : localCameralCover π a ⟶ localCameralCover π a :=
  Over.homMk (pullback.map a π a π (𝟙 _) (ρ w) (𝟙 c)
      (by simp only [Category.comp_id, Category.id_comp]) (by simp only [Category.comp_id, hρ w]))
    ((pullback.lift_fst _ _ _).trans (Category.comp_id _))

end Scheme

variable (O C A : Type u) [CommRing O] [CommRing C] [CommRing A] [Algebra C O] [Algebra C A]

/-- The ring of the normalised cameral cover: the integral closure of `B = Ō ⊗_C A` in its total
ring of fractions (`t = Spec A → c = Spec C`, the point `a` making `Ō` a `C`-algebra).
See more: ngo-lemme-fondamental, §3.8, p. 49, prose.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
abbrev normalizedCameralRing : Type u := integralClosure (O ⊗[C] A) (FractionRing (O ⊗[C] A))

/-- The normalised cameral cover `X̃‾_{a,v̄} → X̄_v̄ = Spec Ō`.
See more: ngo-lemme-fondamental, §3.8, p. 49, prose.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
def normalizedCameralCover : Over (Spec (CommRingCat.of O)) :=
  Over.mk (Spec.map (CommRingCat.ofHom ((algebraMap (O ⊗[C] A) (normalizedCameralRing O C A)).comp
    Algebra.TensorProduct.includeLeftRingHom)))

variable {O C A} in
/-- The action of `w ∈ W` on the normalised cameral ring, for `ρ : W →* Aut_C(A)` (`W` acting on
`t = Spec A` over `c`): `id_Ō ⊗ ρ(w)` on `B = Ō ⊗_C A`, extended to the total ring of fractions
(a ring automorphism preserves the non-zero-divisors) and restricted to the integral closure.
See more: ngo-lemme-fondamental, §3.8, p. 49, prose.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
def normalizedCameralRing.weylAct {W : Type*} [Monoid W] (ρ : W →* (A ≃ₐ[C] A)) (w : W) :
    normalizedCameralRing O C A →+* normalizedCameralRing O C A :=
  have he : nonZeroDivisors (O ⊗[C] A) ≤ (nonZeroDivisors (O ⊗[C] A)).comap
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := C) (A₁ := O)) (ρ w)).toRingHom :=
    Submonoid.map_le_iff_le_comap.mp (MulEquivClass.map_nonZeroDivisors
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := C) (A₁ := O)) (ρ w))).le
  have hi : ∀ y : normalizedCameralRing O C A, _root_.IsIntegral (O ⊗[C] A)
      (IsLocalization.map (S := FractionRing (O ⊗[C] A)) (FractionRing (O ⊗[C] A)) _ he y.1) :=
    fun y => IsIntegral.map_of_comp_eq _ _
      (IsLocalization.map_comp (S := FractionRing (O ⊗[C] A)) he).symm y.2
  RingHom.codRestrict ((IsLocalization.map (S := FractionRing (O ⊗[C] A))
      (FractionRing (O ⊗[C] A)) _ he).comp
      (algebraMap (normalizedCameralRing O C A) (FractionRing (O ⊗[C] A)))) _ hi

variable {O C A} in
/-- The action of `w ∈ W` on `X̃‾_{a,v̄}` over `X̄_v̄`: `Spec` of the ring map
`normalizedCameralRing.weylAct ρ w` (`id_Ō ⊗ ρ(w)` fixes `Ō`; `Spec` is contravariant, so
`w ↦` this is a right action).
See more: ngo-lemme-fondamental, §3.8, p. 49, prose.
Catalogue: nt-con-normalization-of-the-cameral-cover. -/
def normalizedCameralCover.weylAct {W : Type*} [Monoid W] (ρ : W →* (A ≃ₐ[C] A)) (w : W) :
    normalizedCameralCover O C A ⟶ normalizedCameralCover O C A :=
  Over.homMk (Spec.map (CommRingCat.ofHom (normalizedCameralRing.weylAct ρ w))) (by
    simp only [normalizedCameralCover, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    have h := IsLocalization.map_eq (M := nonZeroDivisors (O ⊗[C] A))
      (T := nonZeroDivisors (O ⊗[C] A)) (S := FractionRing (O ⊗[C] A))
      (Q := FractionRing (O ⊗[C] A))
      (Submonoid.map_le_iff_le_comap.mp (MulEquivClass.map_nonZeroDivisors
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := C) (A₁ := O)) (ρ w))).le)
      (Algebra.TensorProduct.includeLeftRingHom (R := C) (B := A) x)
    exact h.trans (congrArg _ (by
      simp only [AlgEquiv.refl_toAlgHom, AlgHom.toRingHom_eq_coe,
        Algebra.TensorProduct.includeLeftRingHom_apply, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one])))

/-- A monodromy homomorphism `π_a• : Gal(F̄/F) → W` of the `W`-torsor `Spec L → Spec F` at the
geometric point `x : L → F̄`: `σ ∘ x = x ∘ ρ(π_a• σ)` for every `σ`.
See more: ngo-lemme-fondamental, §3.7, p. 47, equations (3.7.3)-(3.7.4).
Catalogue: nt-con-monodromy-homomorphism-and-defect-of-a-chevalley-base-point. -/
structure CameralMonodromy {F L W : Type*} [Field F] [CommRing L] [Algebra F L] [Group W]
    (ρ : W →* (L ≃ₐ[F] L)) (x : L →ₐ[F] AlgebraicClosure F) where
  /-- The homomorphism `π_a• : I_v → W`. -/
  hom : Field.absoluteGaloisGroup F →* W
  /-- `σ ∘ x = x ∘ ρ(π_a• σ)`. -/
  galois_comp : ∀ σ : Field.absoluteGaloisGroup F,
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F).toAlgHom.comp x = x.comp (ρ (hom σ)).toAlgHom

/-- The defect `c_v̄(a) = dim t − dim t^{φ(Γ)}` of `φ : Γ → W` (`φ = π_a•`, `W` acting on `t`).
See more: ngo-lemme-fondamental, §3.7, p. 47, equations (3.7.3)-(3.7.4).
Catalogue: nt-con-monodromy-homomorphism-and-defect-of-a-chevalley-base-point. -/
def monodromyDefect {K V Γ W : Type*} [Field K] [AddCommGroup V] [Module K V] [Group Γ]
    [Group W] (ρt : Representation K W V) (φ : Γ →* W) : ℕ :=
  Module.finrank K V - Module.finrank K (Representation.invariants (MonoidHom.comp ρt φ))

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- `J_a(F̄_v) ≅ I_γ(F̄_v)` acts on `M_v(γ)` by `j·[g] = [θ(j)g]`.
See more: ngo-lemme-fondamental, p. 42, prose.
Catalogue: nt-con-symmetry-group-action-on-an-affine-springer-fiber. -/
instance centralizerMulAction (γ : lieAlgebra k H (LaurentSeries R)) :
    MulAction (loopCentralizer k H R γ) (affineSpringerFiber k H R γ) where
  smul j x := ⟨(j : LoopGroup k H R) • x.1, by
    obtain ⟨g, hg, hγ⟩ := x.2
    refine ⟨(j : LoopGroup k H R) * g, by rw [← hg]; rfl, ?_⟩
    have hs : (j : LoopGroup k H R)⁻¹ • toConv γ.1 = toConv γ.1 := (j⁻¹).2
    rwa [mul_inv_rev, mul_smul, hs]⟩
  one_smul x := Subtype.ext (one_smul (LoopGroup k H R) x.1)
  mul_smul j j' x := Subtype.ext (mul_smul (j : LoopGroup k H R) (j' : LoopGroup k H R) x.1)

end AlgebraicGeometry

namespace AlgebraicGroup

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  {c : CommAlgCat.{u} k ⥤ Type u} (ε : c ⟶ lieAlgebraFunctor G ⋙ forget GrpCat)

/-- `J_a = h_a^* J`, the pullback of the regular centralizer along `h_a : Spec O → c`
(`a ∈ c(O)`): the group functor `(S, f : O → S) ↦ J(S, c(f)(a))` on `O`-algebras.
See more: ngo-lemme-fondamental, §3.3, unnumbered.
Catalogue: nt-con-pullback-of-the-regular-centralizer-along-a. -/
def regularCentralizerPullback {O : CommAlgCat.{u} k} (a : c.obj O) :
    (coyoneda.obj (op O)).Elements ⥤ GrpCat.{u} :=
  CategoryOfElements.map (coyonedaEquiv.symm a) ⋙ regularCentralizer G ε

variable (R : Type u) [CommRing R] [Algebra k R]

/-- `R[[ϖ]]` as an `O_v = k[[ϖ]]`-algebra.
See more: ngo-lemme-fondamental, §3.3, unnumbered.
Catalogue: nt-def-symmetry-group-of-an-affine-springer-fiber. -/
def arcElement : (coyoneda.obj (op (CommAlgCat.of k (PowerSeries k)))).Elements :=
  ⟨CommAlgCat.of k (PowerSeries R), CommAlgCat.ofHom (PowerSeries.mapAlgHom (Algebra.ofId k R))⟩

/-- `R((ϖ))` as an `O_v = k[[ϖ]]`-algebra.
See more: ngo-lemme-fondamental, §3.3, unnumbered.
Catalogue: nt-def-symmetry-group-of-an-affine-springer-fiber. -/
def loopElement : (coyoneda.obj (op (CommAlgCat.of k (PowerSeries k)))).Elements :=
  ⟨CommAlgCat.of k (LaurentSeries R), CommAlgCat.ofHom
    ((LaurentSeries.ofPowerSeriesAlgHom k R).comp (PowerSeries.mapAlgHom (Algebra.ofId k R)))⟩

/-- The `O_v`-algebra map `R[[ϖ]] → R((ϖ))`.
See more: ngo-lemme-fondamental, §3.3, unnumbered.
Catalogue: nt-def-symmetry-group-of-an-affine-springer-fiber. -/
def arcToLoop : arcElement R ⟶ loopElement (k := k) R :=
  ⟨CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k R), rfl⟩

/-- The symmetry group `P_v(J_a)(R) = J_a(R((ϖ)))/J_a(R[[ϖ]])` (torsors trivialised on `X•_v`).
See more: ngo-lemme-fondamental, §3.3, unnumbered.
Catalogue: nt-def-symmetry-group-of-an-affine-springer-fiber. -/
abbrev symmetryGroup (a : c.obj (CommAlgCat.of k (PowerSeries k))) : Type u :=
  (regularCentralizerPullback G ε a).obj (loopElement R) ⧸
    ((regularCentralizerPullback G ε a).map (arcToLoop R)).hom.range

end AlgebraicGroup
