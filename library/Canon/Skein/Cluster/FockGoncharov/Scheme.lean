import Canon.Skein.Cluster.FockGoncharov.Seed
import Canon.Skein.Cluster.FockGoncharov.Mutation
import Canon.Skein.Cluster.FockGoncharov.PositiveSpace


noncomputable section

open CategoryTheory CategoryTheory.Limits Module

namespace ClusterEnsemble.LatticeSeed

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)

def rightKernel : Submodule ℤ Λ := LinearMap.ker s.bracket.flip

def kernelLattice : Submodule ℤ (Dual ℤ s.quasidualLattice) :=
  s.rightKernel.map (s.delta : Λ →ₗ[ℤ] Dual ℤ s.quasidualLattice)

abbrev haTorus : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.torusScheme ℤ (Dual ℤ s.kernelLattice)

def haCocharacter (β : s.kernelLattice) : AlgebraicGeometry.torusScheme ℤ ℤ ⟶ s.haTorus :=
  AlgebraicGeometry.latticeTorus.cocharacter ℤ (Dual.eval ℤ s.kernelLattice β)

def haAction :
    AlgebraicGeometry.torusScheme ℤ (Dual ℤ s.kernelLattice × s.quasidualLattice) ⟶ s.aTorus :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℤ
    ((s.kernelLattice.subtype.dualMap ∘ₗ Dual.eval ℤ s.quasidualLattice).toAddMonoidHom.prod
      (AddMonoidHom.id s.quasidualLattice))))

end ClusterEnsemble.LatticeSeed

namespace ClusterEnsemble

def graphMap {A X : AlgebraicGeometry.Scheme} (p : A ⟶ X) : A ⟶ X ⨯ A :=
  diag A ≫ prod.map p (𝟙 A)

end ClusterEnsemble

namespace AlgebraicGeometry

universe u v

def Scheme.Hom.functionFieldPullback {Z Y : Scheme.{u}} [IrreducibleSpace Z] [IrreducibleSpace Y]
    (f : Z ⟶ Y) [IsOpenImmersion f] : Y.functionField ⟶ Z.functionField :=
  (Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f))).inv ≫
    f.stalkMap (genericPoint Z)

def Scheme.Hom.flatFunctionFieldPullback {Z Y : Scheme.{u}} [IrreducibleSpace Z]
    [IrreducibleSpace Y] (f : Z ⟶ Y) [Flat f] : Y.functionField ⟶ Z.functionField :=
  (Y.presheaf.stalkCongr (.of_eq (by
    obtain ⟨x, hx, hfx⟩ := Flat.generalizingMap f (genericPoint_specializes (f (genericPoint Z)))
    rw [← hfx, (hx.antisymm (genericPoint_specializes x)).eq]))).inv ≫
    f.stalkMap (genericPoint Z)

namespace latticeTorus

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

instance instAlgebraAddMonoidAlgebraIntCarrierFunctionField :
    Algebra (AddMonoidAlgebra ℤ Λ) (torusScheme ℤ Λ).functionField :=
  instAlgebraCarrierFunctionFieldSpec (.of (AddMonoidAlgebra ℤ Λ))

variable (Λ) in
def functionFieldEquiv : (torusScheme ℤ Λ).functionField ≃+* (torusScheme ℚ Λ).functionField :=
  letI : Algebra (AddMonoidAlgebra ℤ Λ) (torusScheme ℚ Λ).functionField :=
    ((algebraMap (AddMonoidAlgebra ℚ Λ) _).comp
      (AddMonoidAlgebra.mapRingHom Λ (Int.castRingHom ℚ))).toAlgebra
  haveI : IsFractionRing (AddMonoidAlgebra ℤ Λ) (torusScheme ℤ Λ).functionField :=
    functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℤ Λ))
  haveI : IsFractionRing (AddMonoidAlgebra ℤ Λ) (torusScheme ℚ Λ).functionField := by
    classical
    let i := AddMonoidAlgebra.mapRingHom Λ (Int.castRingHom ℚ)
    have hi : Function.Injective i := fun a b h => by
      ext v
      simpa only [AddMonoidAlgebra.coeff_mapRingHom, eq_intCast, Int.cast_inj, i] using
        congrArg (fun x : AddMonoidAlgebra ℚ Λ => x.coeff v) h
    have hden (a : AddMonoidAlgebra ℚ Λ) :
        ∃ n : ℤ, n ≠ 0 ∧ ∃ b, i b = (n : AddMonoidAlgebra ℚ Λ) * a := by
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨1, one_ne_zero, 0, by simp only [map_zero, Int.cast_one, mul_zero]⟩
      | add a b ha hb =>
        obtain ⟨m, hm, a', ha'⟩ := ha
        obtain ⟨n, hn, b', hb'⟩ := hb
        refine ⟨m * n, mul_ne_zero hm hn,
          (n : AddMonoidAlgebra ℤ Λ) * a' + (m : AddMonoidAlgebra ℤ Λ) * b', ?_⟩
        rw [map_add, map_mul, map_mul, map_intCast, map_intCast, ha', hb']
        push_cast
        ring
      | single v q =>
        refine ⟨q.den, by exact_mod_cast q.den_ne_zero, AddMonoidAlgebra.single v q.num, ?_⟩
        rw [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single,
          AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]
        congr 1
        push_cast
        exact (Rat.den_mul_eq_num q).symm
    have hinj : Function.Injective ((algebraMap (AddMonoidAlgebra ℚ Λ)
        (torusScheme ℚ Λ).functionField).comp i) :=
      (IsFractionRing.injective (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField).comp hi
    refine ⟨fun a => ?_, fun z => ?_, fun {a b} h =>
      ⟨1, by simpa only [OneMemClass.coe_one, one_mul] using hinj h⟩⟩
    · exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero a.2))
    · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (AddMonoidAlgebra ℚ Λ)) z
      obtain ⟨m, hm, a', ha'⟩ := hden a
      obtain ⟨n, hn, b', hb'⟩ := hden (b : AddMonoidAlgebra ℚ Λ)
      have hb0 : b' ≠ 0 := by
        rintro rfl
        rw [map_zero, eq_comm, mul_eq_zero] at hb'
        refine hb'.elim (fun h => hn ?_) (nonZeroDivisors.ne_zero b.2)
        rw [AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_eq_zero] at h
        exact_mod_cast h
      refine ⟨⟨n * a', ⟨m * b', mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by
        rw [AddMonoidAlgebra.intCast_def, Ne, AddMonoidAlgebra.single_eq_zero]
        exact_mod_cast hm) hb0)⟩⟩, ?_⟩
      change z * (algebraMap _ _) (i ((m : AddMonoidAlgebra ℤ Λ) * b')) =
        (algebraMap _ _) (i ((n : AddMonoidAlgebra ℤ Λ) * a'))
      simp only [map_mul, map_intCast, ha', hb']
      linear_combination (↑m * ↑n : (torusScheme ℚ Λ).functionField) * hab
  (IsLocalization.algEquiv (nonZeroDivisors (AddMonoidAlgebra ℤ Λ)) _ _).toRingEquiv

end latticeTorus

namespace PositiveSpace

structure Hom (X : PositiveSpace.{u}) (Y : PositiveSpace.{v}) where
  μ : X.G ⥤ Y.G
  m : X.ψ ⋙ PositiveTorus.Birational.toPos ⟶ μ ⋙ Y.ψ ⋙ PositiveTorus.Birational.toPos

def Hom.IsStrict {X : PositiveSpace.{u}} {Y : PositiveSpace.{v}} (F : X.Hom Y) : Prop :=
  ∀ α, ∃ φ : (Y.ψ.obj (F.μ.obj α)).Λ →+ (X.ψ.obj α).Λ, ∀ v,
    PositiveMap.pullback (F.m.app α) ((Y.ψ.obj (F.μ.obj α)).character v) =
      (X.ψ.obj α).character (φ v)

variable (X : PositiveSpace.{u})

def goodLaurent (α : X.G) : Subring (torusScheme ℚ (X.ψ.obj α).Λ).functionField :=
  ⨅ (β : X.G) (f : β ⟶ α), ((algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _).comp
    (AddMonoidAlgebra.mapRingHom (X.ψ.obj β).Λ (Int.castRingHom ℚ))).range.comap
    (PositiveBirationalIso.pullback (X.ψ.map f)).toRingHom

structure GluedScheme (α₀ : X.G) where
  toScheme : Scheme.{0}
  [isIntegral : IsIntegral toScheme]
  chart : ∀ c : Σ α : X.G, α ⟶ α₀, torusScheme ℤ (X.ψ.obj c.1).Λ ⟶ toScheme
  [isOpenImmersion : ∀ c, IsOpenImmersion (chart c)]
  iSup_opensRange : ⨆ c, (chart c).opensRange = ⊤
  pullback_chart : ∀ c d F,
    latticeTorus.functionFieldEquiv _ ((chart d).functionFieldPullback.hom F) =
      (X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
        (latticeTorus.functionFieldEquiv _ ((chart c).functionFieldPullback.hom F))
  maximal : ∀ c d (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) [Nonempty U]
    (φ : U.toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ) [IsOpenImmersion φ],
    (∀ F, φ.functionFieldPullback.hom F = U.ι.functionFieldPullback.hom
      ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))) →
    U.ι ≫ chart d = φ ≫ chart c

attribute [instance] GluedScheme.isIntegral GluedScheme.isOpenImmersion

def IsCompatibleEmbedding {α₀ : X.G} {Z : Scheme.{0}} [IsIntegral Z]
    (i : ∀ c : Σ α : X.G, α ⟶ α₀, Z ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ)
    [∀ c, Flat (i c)] [∀ c, Mono (i c)] : Prop :=
  ∀ c d F, (i c).flatFunctionFieldPullback.hom F =
    (i d).flatFunctionFieldPullback.hom ((latticeTorus.functionFieldEquiv _).symm
      ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))

structure CoreScheme (α₀ : X.G) where
  toScheme : Scheme.{0}
  [isIntegral : IsIntegral toScheme]
  embed : ∀ c : Σ α : X.G, α ⟶ α₀, toScheme ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ
  [flat : ∀ c, Flat (embed c)]
  [mono : ∀ c, Mono (embed c)]
  isCompatible : X.IsCompatibleEmbedding embed
  universal : ∀ (Z : Scheme.{0}) [IsIntegral Z]
    (j : ∀ c : Σ α : X.G, α ⟶ α₀, Z ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ)
    [∀ c, Flat (j c)] [∀ c, Mono (j c)], X.IsCompatibleEmbedding j →
    ∃! u : Z ⟶ toScheme, ∀ c, u ≫ embed c = j c

attribute [instance] CoreScheme.isIntegral CoreScheme.flat CoreScheme.mono

end PositiveSpace

end AlgebraicGeometry
