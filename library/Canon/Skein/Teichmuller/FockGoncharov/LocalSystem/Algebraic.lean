import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem
import Canon.AlgebraicGeometry.CharacterVariety.Betti
import Canon.AlgebraicGeometry.Group.Torsor.Associated
noncomputable section
open CategoryTheory
universe u
namespace GLocalSystem
/-- The monodromic structure on `L_{G,S}`: the character prestack `[Hom(π₁(S, x), 𝒢)/𝒢]` over
commutative `ℚ`-algebras `A`, objects `(A, ρ : π₁(S, x) → 𝒢(A))` (field's loop order), morphisms
a map of algebras with a conjugating element. It depends on `π₁` alone.
Regime: the source has `G` split reductive over `ℚ`; here `𝒢` is any group-valued functor.
Not claimed: fpqc stackification, representability; the de Rham structure and the
Riemann–Hilbert comparison are not given here.
See more: fock-goncharov-moduli-local-systems, p. 35, prose, start of §2.
Catalogue: qt-def-monodromic-and-de-rham-algebraic-structures-on-the-moduli-st. -/
abbrev monodromicAlgebraicStack (𝒢 : CommAlgCat.{0} (CommRingCat.of ℚ) ⥤ GrpCat.{0})
    (X : Type) [TopologicalSpace X] (x : X) : Type _ :=
  AlgebraicGeometry.Space.CharacterStack (FundamentalGroup.Concat X x) 𝒢
end GLocalSystem
namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}

/-- The localization `R → R_f` of a `k`-algebra `R` at an element `f`. -/
def toAway (f : R) : R ⟶ CommAlgCat.of k (Localization.Away f) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))

/-- The localization `R → R_p` of a `k`-algebra `R` at a prime `p`. -/
def toAtPrime (p : PrimeSpectrum R) : R ⟶ CommAlgCat.of k (Localization.AtPrime p.asIdeal) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.AtPrime p.asIdeal))

instance (f : R) : Epi (toAway f) where
  left_cancellation _ _ h := CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (.powers f) (congrArg (fun a => a.hom.toRingHom) h)))

instance (p : PrimeSpectrum R) : Epi (toAtPrime p) where
  left_cancellation _ _ h := CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext p.asIdeal.primeCompl (congrArg (fun a => a.hom.toRingHom) h)))

theorem isUnit_toAway (f : R) : IsUnit ((toAway f).hom f) :=
  IsLocalization.Away.algebraMap_isUnit f

theorem isUnit_toAtPrime {p : PrimeSpectrum R} {f : R} (h : f ∉ p.asIdeal) :
    IsUnit ((toAtPrime p).hom f) :=
  IsLocalization.map_units _ (⟨f, h⟩ : p.asIdeal.primeCompl)

/-- The map `R_f → S` of `φ : R ⟶ S` with `φ(f)` invertible. -/
def awayLift (φ : R ⟶ S) {f : R} (h : IsUnit (φ.hom f)) :
    CommAlgCat.of k (Localization.Away f) ⟶ S :=
  CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := .powers f) (f := φ.hom) (by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact h.pow n))

@[reassoc (attr := simp)]
theorem toAway_awayLift (φ : R ⟶ S) {f : R} (h : IsUnit (φ.hom f)) :
    toAway f ≫ awayLift φ h = φ :=
  CommAlgCat.hom_ext (AlgHom.ext (IsLocalization.lift_eq _))

/-- The map `R_p → S` of `φ : R ⟶ S` with `φ(f)` invertible for `f ∉ p`. -/
def atPrimeLift (φ : R ⟶ S) {p : PrimeSpectrum R} (h : ∀ f ∉ p.asIdeal, IsUnit (φ.hom f)) :
    CommAlgCat.of k (Localization.AtPrime p.asIdeal) ⟶ S :=
  CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := p.asIdeal.primeCompl) (f := φ.hom)
    fun y => h y y.2)

@[reassoc (attr := simp)]
theorem toAtPrime_atPrimeLift (φ : R ⟶ S) {p : PrimeSpectrum R}
    (h : ∀ f ∉ p.asIdeal, IsUnit (φ.hom f)) : toAtPrime p ≫ atPrimeLift φ h = φ :=
  CommAlgCat.hom_ext (AlgHom.ext (IsLocalization.lift_eq _))

/-- The map of local rings `R_q → S_p`, `q = φ⁻¹(p)`, of `φ : R ⟶ S`. -/
def atPrimeMap (φ : R ⟶ S) (p : PrimeSpectrum S) :
    CommAlgCat.of k (Localization.AtPrime (PrimeSpectrum.comap φ.hom.toRingHom p).asIdeal) ⟶
      CommAlgCat.of k (Localization.AtPrime p.asIdeal) :=
  atPrimeLift (φ ≫ toAtPrime p) fun _ h => isUnit_toAtPrime h

@[reassoc (attr := simp)]
theorem toAtPrime_atPrimeMap (φ : R ⟶ S) (p : PrimeSpectrum S) :
    toAtPrime _ ≫ atPrimeMap φ p = φ ≫ toAtPrime p :=
  toAtPrime_atPrimeLift _ _

theorem notMem_of_comp_eq {p : PrimeSpectrum R} {f : R}
    {a : CommAlgCat.of k (Localization.Away f) ⟶ CommAlgCat.of k (Localization.AtPrime p.asIdeal)}
    (h : toAway f ≫ a = toAtPrime p) : f ∉ p.asIdeal := by
  have h1 : IsUnit (algebraMap R (Localization.AtPrime p.asIdeal) f) := by
    have := (isUnit_toAway f).map a.hom
    rwa [← AlgHom.comp_apply, ← CommAlgCat.hom_comp, h] at this
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal f).1 h1

variable (F : CommAlgCat.{u} k ⥤ Type u)

theorem map_eq_map_map {p : PrimeSpectrum R} {X Y : CommAlgCat.{u} k}
    {a : CommAlgCat.of k (Localization.AtPrime p.asIdeal) ⟶ X} {b : X ⟶ Y}
    {c : CommAlgCat.of k (Localization.AtPrime p.asIdeal) ⟶ Y}
    (h : toAtPrime p ≫ c = toAtPrime p ≫ a ≫ b) (x) : F.map c x = F.map b (F.map a x) := by
  rw [(cancel_epi _).1 h, F.map_comp, comp_apply]

theorem map_eq_self {p : PrimeSpectrum R} {a : CommAlgCat.of k (Localization.AtPrime p.asIdeal) ⟶
      CommAlgCat.of k (Localization.AtPrime p.asIdeal)}
    (h : toAtPrime p ≫ a = toAtPrime p) (x) : F.map a x = x := by
  rw [(cancel_epi_id _).1 h, F.map_id, id_apply]

/-- A section over `Spec R` of the Zariski sheaf associated with a functor `F` on commutative
`k`-algebras: a family of germs `s_p ∈ F(R_p)`, `p ∈ Spec R`, which near every prime comes from a
point over some `R_f`.

Convention: `F` is meant to commute with filtered colimits, as the points of an algebraic group and their cosets do, so that the stalk at `p` is `F(R_p)`; for other functors `F` the sheaf can have more germs. -/
@[ext]
structure ZariskiSection (R : CommAlgCat.{u} k) where
  /-- The germ at the prime `p`. -/
  germ (p : PrimeSpectrum R) : F.obj (CommAlgCat.of k (Localization.AtPrime p.asIdeal))
  exists_away (p : PrimeSpectrum R) : ∃ f ∉ p.asIdeal,
    ∃ x : F.obj (CommAlgCat.of k (Localization.Away f)),
      ∀ q a, toAway f ≫ a = toAtPrime q → F.map a x = germ q

/-- The Zariski sheaf associated with a functor `F` on commutative `k`-algebras. -/
def zariskiSheaf : CommAlgCat.{u} k ⥤ Type u where
  obj := ZariskiSection F
  map {R S} φ := TypeCat.ofHom fun s => ⟨fun p => F.map (atPrimeMap φ p) (s.germ _), fun p => by
    obtain ⟨f, hf, x, hx⟩ := s.exists_away (PrimeSpectrum.comap φ.hom.toRingHom p)
    have hu : IsUnit ((φ ≫ toAway (φ.hom f)).hom f) := isUnit_toAway (φ.hom f)
    refine ⟨φ.hom f, hf, F.map (awayLift _ hu) x, fun q a ha => ?_⟩
    have hq : f ∉ (PrimeSpectrum.comap φ.hom.toRingHom q).asIdeal :=
      (notMem_of_comp_eq ha : φ.hom f ∉ q.asIdeal)
    rw [← hx _ (awayLift (toAtPrime _) (isUnit_toAtPrime hq)) (toAway_awayLift _ _),
      ← comp_apply, ← comp_apply, ← F.map_comp, ← F.map_comp]
    refine congrArg (fun a => F.map a x) ((cancel_epi (toAway f)).1 ?_)
    rw [toAway_awayLift_assoc, Category.assoc, ha, toAway_awayLift_assoc, toAtPrime_atPrimeMap]⟩
  map_id R := by
    ext s p
    exact map_eq_self F (toAtPrime_atPrimeMap (𝟙 R) p) (s.germ p)
  map_comp φ ψ := by
    ext s p
    exact map_eq_map_map F ((toAtPrime_atPrimeMap (φ ≫ ψ) p).trans ((Category.assoc φ ψ _).trans
      (by rw [← toAtPrime_atPrimeMap ψ, ← toAtPrime_atPrimeMap_assoc φ]; rfl))) (s.germ _)

/-- The map from a functor `F` to its Zariski sheaf: the germs of a point. -/
def toZariskiSheaf : F ⟶ zariskiSheaf F where
  app R := TypeCat.ofHom fun x => ⟨fun p => F.map (toAtPrime p) x, fun p =>
    ⟨1, (Ideal.ne_top_iff_one _).1 p.2.ne_top, F.map (toAway 1) x, fun q a ha => by
      rw [← comp_apply, ← F.map_comp, ha]⟩⟩
  naturality R S φ := by
    ext x
    refine ZariskiSection.ext (funext fun p => ?_)
    change F.map (toAtPrime p) (F.map φ x) = F.map (atPrimeMap φ p) (F.map (toAtPrime _) x)
    rw [← comp_apply, ← comp_apply, ← F.map_comp, ← F.map_comp, toAtPrime_atPrimeMap]

/-- A group functor acting on `F` acts on the Zariski sheaf of `F`, by its action on germs. -/
abbrev zariskiSheafMulAction {F} (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [∀ R, MulAction (G.obj R) (F.obj R)]
    (hF : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : G.obj R) (x : F.obj R),
      F.map φ (g • x) = (G.map φ).hom g • F.map φ x) (R : CommAlgCat.{u} k) :
    MulAction (G.obj R) ((zariskiSheaf F).obj R) where
  smul g s := ⟨fun p => (G.map (toAtPrime p)).hom g • s.germ p, fun p => by
    obtain ⟨f, hf, x, hx⟩ := s.exists_away p
    refine ⟨f, hf, (G.map (toAway f)).hom g • x, fun q a ha => ?_⟩
    rw [hF, hx q a ha, ← ha, G.map_comp]
    rfl⟩
  one_smul s := ZariskiSection.ext (funext fun p =>
    (congrArg (· • s.germ p) (map_one (G.map (toAtPrime p)).hom)).trans (one_smul _ _))
  mul_smul g h s := ZariskiSection.ext (funext fun p =>
    (congrArg (· • s.germ p) (map_mul (G.map (toAtPrime p)).hom g h)).trans (mul_smul _ _ _))

end ComplementaryLemmas
namespace FramedRepresentation
variable (𝒢 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (ℬ : ∀ R, Subgroup (𝒢.obj R))
  (hℬ : ∀ {R R'} (f : R ⟶ R'), ℬ R ≤ (ℬ R').comap (𝒢.map f).hom) (g n : ℕ) {J : Type}
  (hole : J → Option (Fin n))
variable {𝒢 ℬ} in
/-- The map of flags `𝒢(R) ⧸ ℬ(R) → 𝒢(R') ⧸ ℬ(R')` along `f : R ⟶ R'`.
See more: fock-goncharov-moduli-local-systems, p. 37, prose (auxiliary; the printed notion is
algebraicStack).
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
def flagMap {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') (h : ℬ R ≤ (ℬ R').comap (𝒢.map f).hom) :
    𝒢.obj R ⧸ ℬ R → 𝒢.obj R' ⧸ ℬ R' :=
  Quotient.map' (𝒢.map f).hom fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have h' := h hab
    rwa [Subgroup.mem_comap, map_mul, map_inv] at h'
variable {𝒢 ℬ} in
theorem flagMap_smul {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R')
    (h : ℬ R ≤ (ℬ R').comap (𝒢.map f).hom) (x : 𝒢.obj R) (q : 𝒢.obj R ⧸ ℬ R) :
    flagMap f h (x • q) = (𝒢.map f).hom x • flagMap f h q := by
  induction q using QuotientGroup.induction_on with
  | H a => exact congrArg (QuotientGroup.mk (s := ℬ R')) (map_mul (𝒢.map f).hom x a)
variable {𝒢 ℬ g n hole} in
/-- The image of a framed representation along `f : R ⟶ R'`.
See more: fock-goncharov-moduli-local-systems, Definition 2.2 (auxiliary; the printed notion is
algebraicStack).
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
def mapPoints {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') (h : ℬ R ≤ (ℬ R').comap (𝒢.map f).hom)
    (r : FramedRepresentation (𝒢.obj R) (ℬ R) g n hole) :
    FramedRepresentation (𝒢.obj R') (ℬ R') g n hole where
  α i := (𝒢.map f).hom (r.α i)
  β i := (𝒢.map f).hom (r.β i)
  γ k := (𝒢.map f).hom (r.γ k)
  flag j := flagMap f h (r.flag j)
  relation := by
    simpa only [map_mul, map_one, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement] using congrArg (𝒢.map f).hom r.relation
  mem_stabilizer j k hk := by rw [← flagMap_smul, r.mem_stabilizer j k hk]
/-- `R ↦` the framed representations into `𝒢(R)` with flags in `𝒢(R) ⧸ ℬ(R)`.
See more: fock-goncharov-moduli-local-systems, Definition 2.2 (auxiliary; the printed notion is
algebraicStack). -/
def cosetPointsFunctor : CommAlgCat.{0} ℚ ⥤ Type where
  obj R := FramedRepresentation (𝒢.obj R) (ℬ R) g n hole
  map f := TypeCat.ofHom (mapPoints (hole := hole) f (hℬ f))
  map_id R := by
    ext r
    all_goals first
      | (change (𝒢.map (𝟙 R)).hom _ = _
         rw [𝒢.map_id]
         rfl)
      | (rename_i j
         change flagMap (𝟙 R) (hℬ (𝟙 R)) (r.flag j) = r.flag j
         induction r.flag j using QuotientGroup.induction_on with
         | H a =>
           change QuotientGroup.mk ((𝒢.map (𝟙 R)).hom a) = _
           rw [𝒢.map_id]
           rfl)
  map_comp f f' := by
    ext r
    all_goals first
      | (change (𝒢.map (f ≫ f')).hom _ = _
         rw [𝒢.map_comp]
         rfl)
      | (rename_i j
         change flagMap (f ≫ f') (hℬ (f ≫ f')) (r.flag j) =
           flagMap f' (hℬ f') (flagMap f (hℬ f) (r.flag j))
         induction r.flag j using QuotientGroup.induction_on with
         | H a =>
           change QuotientGroup.mk ((𝒢.map (f ≫ f')).hom a) = _
           rw [𝒢.map_comp]
           rfl)
variable {𝒢 ℬ g n hole} in
theorem mapPoints_smul {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R')
    (h : ℬ R ≤ (ℬ R').comap (𝒢.map f).hom) (x : 𝒢.obj R)
    (r : FramedRepresentation (𝒢.obj R) (ℬ R) g n hole) :
    mapPoints f h (x • r) = (𝒢.map f).hom x • mapPoints f h r := by
  have hc (a : 𝒢.obj R) : (𝒢.map f).hom (x * a * x⁻¹) =
      (𝒢.map f).hom x * (𝒢.map f).hom a * ((𝒢.map f).hom x)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
  exact FramedRepresentation.ext (funext fun _ => hc _) (funext fun _ => hc _)
    (funext fun _ => hc _) (funext fun _ => flagMap_smul f h x _)
/-- `X̃_{G,Ŝ}` as a functor on commutative `ℚ`-algebras: the Zariski sheaf associated with
`R ↦` the framed representations into `𝒢(R)` with flags in `𝒢(R) ⧸ ℬ(R)` (`ℬ` a subgroup functor,
e.g. a Borel subgroup's points). So an `R`-point is given by such framed representations locally on
`Spec R`, and over a field the points are the framed representations of the source. For `𝒢` the
points of a split reductive group and `ℬ` those of a Borel subgroup the flags over `R` are the
`R`-points of the flag variety `G/B`, since `G → G/B` has sections locally.
See more: fock-goncharov-moduli-local-systems, Definition 2.2 (auxiliary; the printed notion is
algebraicStack).
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
def pointsFunctor : CommAlgCat.{0} ℚ ⥤ Type :=
  ComplementaryLemmas.zariskiSheaf (cosetPointsFunctor 𝒢 ℬ hℬ g n hole)
/-- The framed representations with flags in `𝒢(R) ⧸ ℬ(R)` as `R`-points of `X̃_{G,Ŝ}`. -/
def toPointsFunctor : cosetPointsFunctor 𝒢 ℬ hℬ g n hole ⟶ pointsFunctor 𝒢 ℬ hℬ g n hole :=
  ComplementaryLemmas.toZariskiSheaf _
/-- `𝒢(R)` acts on `X̃_{G,Ŝ}(R)` by simultaneous conjugation and translation of the flags.
See more: fock-goncharov-moduli-local-systems, p. 37, prose (auxiliary; the printed notion is
algebraicStack).
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
instance pointsFunctor.instMulAction (R : CommAlgCat.{0} ℚ) :
    MulAction (𝒢.obj R) ((pointsFunctor 𝒢 ℬ hℬ g n hole).obj R) :=
  letI (R : CommAlgCat.{0} ℚ) : MulAction (𝒢.obj R)
      ((cosetPointsFunctor 𝒢 ℬ hℬ g n hole).obj R) :=
    inferInstanceAs (MulAction (𝒢.obj R) (FramedRepresentation (𝒢.obj R) (ℬ R) g n hole))
  ComplementaryLemmas.zariskiSheafMulAction 𝒢 (fun f x r => mapPoints_smul f (hℬ f) x r) R
/-- The moduli stack `X_{G,Ŝ} = X̃_{G,Ŝ}/G`: the quotient stack `[X̃_{G,Ŝ}/𝒢]` on commutative
`ℚ`-algebras, `𝒢` acting by simultaneous conjugation and translation of the flags. Its `R`-points
are `𝒢`-torsors `E → Spec R` with an equivariant map `E → X̃_{G,Ŝ}`; for an affine group scheme `𝒢`
they form a groupoid.
Regime: the source has `G` split reductive over a field `F` and `ℬ` a Borel subgroup, with
`Bⱼ ∈ B(F) = G(F)/B(F)`; here `𝒢` and `ℬ` are any group and subgroup functors.
Not claimed: that these groupoids satisfy descent, algebraicity, that `X̃` is an affine variety.
See more: fock-goncharov-moduli-local-systems, p. 37, prose.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
def algebraicStack : Pseudofunctor (LocallyDiscrete (CommAlgCat.{0} ℚ)) Cat.{1, 1} :=
  AlgebraicGeometry.Prestack.quotientStack 𝒢 (pointsFunctor 𝒢 ℬ hℬ g n hole)
end FramedRepresentation
