import Canon.Models.AdditiveGroupHopf
import Canon.RepresentationTheory.GeometricLanglands.Satake.SemiInfinite
import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# Tests of the semi-infinite induction functors

A sheaf of weights on a set is a set of integers at each point. For a dimension function on sets the
direct image `f_!` raises weights by the relative dimension of `f`, and the inverse image `f^*`
keeps them; so the right adjoint `f^!` of `f_!` lowers them, and `f^*` and `f^!` differ as they do
for a smooth map. The tests show that the semi-infinite induction functor and the functors between
spherical categories use `f^!`.
-/

noncomputable section

namespace RefinedNotions.WeightSheaf

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry

open scoped Pointwise

/-- The sheaves of weights on `X`: a set of integers at each point. -/
def Weights (X : Type) : Type := X → Set ℤ

instance (X : Type) : CompleteLattice (Weights X) := inferInstanceAs (CompleteLattice (X → Set ℤ))

/-- The constant sheaf of weight `w`. -/
def const (X : Type) (w : ℤ) : Weights X := fun _ => {w}

/-- Weights add in tensor products. -/
def tensor {X : Type} (M N : Weights X) : Weights X := fun x => M x + N x

theorem tensor_mono {X : Type} {M M' N N' : Weights X} (h : M ≤ M') (h' : N ≤ N') :
    tensor M N ≤ tensor M' N' :=
  fun x => Set.add_subset_add (h x) (h' x)

instance (X : Type) : MonoidalCategory (Weights X) where
  tensorObj := tensor
  whiskerLeft _ _ _ f := homOfLE (tensor_mono le_rfl f.le)
  whiskerRight f _ := homOfLE (tensor_mono f.le le_rfl)
  tensorHom f g := homOfLE (tensor_mono f.le g.le)
  tensorUnit := const X 0
  associator M N P := eqToIso (funext fun x => add_assoc (M x) (N x) (P x))
  leftUnitor M := eqToIso (funext fun x => zero_add (M x))
  rightUnitor M := eqToIso (funext fun x => add_zero (M x))
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Functors of weights with the same values are isomorphic. -/
def isoOf {X Y : Type} {A B : Weights X ⥤ Weights Y} (h : ∀ M, A.obj M = B.obj M) : A ≅ B :=
  NatIso.ofComponents (fun M => eqToIso (h M)) fun _ => Subsingleton.elim _ _

/-- The cohomological shift does not change weights. -/
instance (X : Type) : HasShift (Weights X) ℤ := hasShiftMk (Weights X) ℤ
  { F := fun _ => 𝟭 _
    zero := Iso.refl _
    add := fun _ _ => isoOf fun _ => rfl
    assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
    zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
    add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }

open Classical in
/-- The dimension of a set: `0` for at most one point, `1` otherwise. -/
def dim (X : Type) : ℤ := if Nontrivial X then 1 else 0

theorem dim_of_subsingleton (X : Type) [Subsingleton X] : dim X = 0 :=
  if_neg (not_nontrivial X)

theorem dim_of_nontrivial (X : Type) [h : Nontrivial X] : dim X = 1 :=
  if_pos h

/-- The inverse image along `f`, with weights lowered by `c`. -/
def pullBy {X Y : Type} (f : X → Y) (c : ℤ) : Weights Y ⥤ Weights X where
  obj N x := {w | w + c ∈ N (f x)}
  map h := homOfLE fun x _ hw => h.le (f x) hw

/-- The direct image `f_!`: the union over the fibres, with weights raised by the relative
dimension. -/
def push {X Y : Type} (f : X → Y) : Weights X ⥤ Weights Y where
  obj M y := {w | ∃ x, f x = y ∧ w - (dim X - dim Y) ∈ M x}
  map h := homOfLE fun _ _ ⟨x, hx, hw⟩ => ⟨x, hx, h.le x hw⟩

/-- The formalism of sheaves of weights. -/
def formalism : ShriekSheafFormalism.{0} Type where
  D := Weights
  pull f := pullBy f 0
  pushShriek f := push f
  pullMonoidal f := Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (funext fun x => by simp [pullBy]; rfl)
      μIso := fun M N => eqToIso (funext fun x => by simp [pullBy]; rfl)
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }
  pullId X := isoOf fun M => funext fun x => by simp [pullBy]
  pullComp f g := isoOf fun M => funext fun x => by simp [pullBy]
  pushShriekId X := isoOf fun M => funext fun x => Set.ext fun w => by simp [push]

/-- Every map is proper: `f_* = f_!`. -/
def directImage : formalism.StarPushforward where
  pushStar f := formalism.pushShriek f
  pushStarId := formalism.pushShriekId
  pushStarComp {X Y Z} f g := isoOf fun M => funext fun z => Set.ext fun w => by
    constructor
    · rintro ⟨x, rfl, hw⟩
      refine ⟨f x, rfl, x, rfl, ?_⟩
      convert hw using 1
      ring
    · rintro ⟨y, rfl, x, rfl, hw⟩
      refine ⟨x, rfl, ?_⟩
      convert hw using 1
      ring
  pushShriekToPushStar _ := 𝟙 _

/-- The exceptional inverse image `f^!` lowers weights by the relative dimension: this functor is
right adjoint to `f_!`. -/
def adjunction {X Y : Type} (f : X ⟶ Y) : formalism.pushShriek f ⊣
    (pullBy f (dim X - dim Y) : formalism.D Y ⥤ formalism.D X) :=
  GaloisConnection.adjunction (X := Weights X) (Y := Weights Y) (l := (push f).obj)
    (u := (pullBy f (dim X - dim Y)).obj) fun M N => by
    constructor
    · intro h x w hw
      exact h (f x) ⟨x, rfl, by simpa using hw⟩
    · rintro h y w ⟨x, rfl, hw⟩
      simpa [pullBy] using h x hw

instance {X Y : Type} (f : X ⟶ Y) : (formalism.pushShriek f).IsLeftAdjoint :=
  (adjunction f).isLeftAdjoint

/-- The exceptional inverse image of a sheaf of weights. -/
theorem pullShriek_obj {X Y : Type} (f : X ⟶ Y) (N : formalism.D Y) :
    (pullShriek formalism f).obj N = (pullBy f (dim X - dim Y)).obj N := by
  let e := ((Adjunction.ofIsLeftAdjoint (formalism.pushShriek f)).rightAdjointUniq
    (adjunction f)).app N
  exact le_antisymm (α := Weights X) (leOfHom (X := Weights X) e.hom)
    (leOfHom (X := Weights X) e.inv)

instance (X : Type) : HasCoproductsOfShape ℤ (formalism.D X) :=
  inferInstanceAs (HasCoproductsOfShape ℤ (Weights X))

/-- A direct sum of sheaves of weights is `B` if `B` is the largest summand. -/
theorem sigma_eq {X : Type} {A : ℤ → Weights X} {B : Weights X} (h : ∀ n, A n ≤ B)
    (h0 : ∃ n, B ≤ A n) : ∐ A = B := by
  obtain ⟨n, hn⟩ := h0
  exact le_antisymm (leOfHom (Sigma.desc fun n => homOfLE (h n)))
    (hn.trans (leOfHom (Sigma.ι A n)))

/-! ### Semi-infinite induction -/

/-- The summand of the induction of a constant sheaf from a point `X_M`. -/
theorem summand_const {XM XP XG : Type} [Subsingleton XM] [Nontrivial XP] (Z : Set XM) (q : XP ⟶ XM)
    (p : XP ⟶ XG) (hG : dim XG = 1) (n : ℤ) :
    ((formalism.restrictExtend Z ⋙ shiftFunctor (formalism.D XM) n ⋙ pullShriek formalism q ⋙
      directImage.pushStar p).obj (const XM 0) : Weights XG) =
      fun y => {w | (∃ x, p x = y ∧ q x ∈ Z) ∧ w = -1} := by
  have hM : dim XM = 0 := dim_of_subsingleton XM
  have hZ : dim Z = 0 := dim_of_subsingleton Z
  have hP : dim XP = 1 := dim_of_nontrivial XP
  refine (congrArg (push p).obj (pullShriek_obj q _)).trans (funext fun y => Set.ext fun w => ?_)
  constructor
  · rintro ⟨x, rfl, z, hz, hw⟩
    have hw : w - (dim XP - dim XG) + (dim XP - dim XM) - (dim Z - dim XM) + 0 = 0 := hw
    exact ⟨⟨x, rfl, (show (z : XM) = q x from hz) ▸ z.2⟩, by omega⟩
  · rintro ⟨⟨x, rfl, hx⟩, rfl⟩
    refine ⟨x, rfl, ⟨q x, hx⟩, rfl, ?_⟩
    change -1 - (dim XP - dim XG) + (dim XP - dim XM) - (dim Z - dim XM) + 0 = 0
    omega

/-- **The induction functor uses `q^!`.** Let `X_M` be a point, in degree `0`, and let `X_P = X_G`
have more than one point. The constant sheaf of weight `0` is induced to that of weight `-1`, by the
relative dimension of `q`; the inverse image `q^*` would give weight `0`. -/
theorem semiInfiniteIndStar_const :
    (formalism.semiInfiniteIndStar directImage (fun n => {_x : Unit | n = 0})
      (TypeCat.ofHom fun _ : Bool => ()) (𝟙 Bool)).obj (const Unit 0) = const Bool (-1) := by
  have e (n : ℤ) := summand_const {_x : Unit | n = 0} (TypeCat.ofHom fun _ : Bool => ()) (𝟙 Bool)
    (dim_of_nontrivial Bool) (-n)
  exact sigma_eq (fun n y w hw => ((Set.ext_iff.1 (congrFun (e n) y) w).1 hw).2)
    ⟨0, fun y w hw => (Set.ext_iff.1 (congrFun (e 0) y) w).2 ⟨⟨y, rfl, rfl⟩, hw⟩⟩

/-! ### Spherical categories -/

section Spherical

open AffineGrassmannian HopfAlgebra Polynomial AdditiveGroupHopf

/-- The affine Grassmannian of the trivial group is a point. -/
instance : Subsingleton (AffineGrassmannian ℚ ℚ ℚ) := by
  have : Subsingleton (LoopGroup ℚ ℚ ℚ) :=
    ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  exact Quotient.instSubsingletonQuotient _

/-- The affine Grassmannian of the additive group has more than one point: `t⁻¹` is no power
series. -/
instance : Nontrivial (AffineGrassmannian ℚ ℚ[X] ℚ) := by
  let g : LoopGroup ℚ ℚ[X] ℚ :=
    Points.ofAlgHom ℚ ℚ[X] (aeval (HahnSeries.single (-1 : ℤ) (1 : ℚ)))
  refine ⟨QuotientGroup.mk 1, QuotientGroup.mk g, fun h => ?_⟩
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h
  rw [inv_one, one_mul] at ha
  have h1 : HahnSeries.ofPowerSeries ℤ ℚ (a.val.ofConv X) = HahnSeries.single (-1 : ℤ) (1 : ℚ) :=
    (congrArg (fun u : LoopGroup ℚ ℚ[X] ℚ => u.val.ofConv X) ha).trans (aeval_X _)
  have h2 := congrArg (fun s => HahnSeries.coeff s (-1)) h1
  simp only [HahnSeries.coeff_single_same] at h2
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range] at h2
  · exact zero_ne_one h2
  · rintro ⟨n, hn⟩
    have hn : (n : ℤ) = -1 := hn
    omega

variable {k : Type} [CommRing k] {H₁ H₂ : Type} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂]

/-- A sheaf of weights on the affine Grassmannian is equivariant if it is constant on the orbits. -/
theorem isEquivariant_iff (M : Weights (AffineGrassmannian k H₂ k)) :
    formalism.IsEquivariant (arcAction k H₂) M ↔ ∀ g x, M (arcAction k H₂ (g, x)) = M x := by
  constructor
  · rintro ⟨e⟩ g x
    have h : (pullBy (arcAction k H₂) 0).obj M = (pullBy (snd (ArcGroup k H₂ k) _) 0).obj M :=
      le_antisymm (leOfHom (X := Weights _) e.hom) (leOfHom (X := Weights _) e.inv)
    ext w
    have hw : w + 0 ∈ M (arcAction k H₂ (g, x)) ↔ w + 0 ∈ M x := Set.ext_iff.1 (congrFun h (g, x)) w
    rwa [add_zero] at hw
  · exact fun h => ⟨eqToIso (funext fun p => Set.ext fun w =>
      Set.ext_iff.1 (h p.1 p.2) (w + 0))⟩

/-- The exceptional inverse image along a map of affine Grassmannians preserves equivariance. -/
theorem isEquivariant_pullShriek (φ : H₂ →ₐc[k] H₁) (M : formalism.D (AffineGrassmannian k H₂ k))
    (hM : formalism.IsEquivariant (arcAction k H₂) M) :
    formalism.IsEquivariant (arcAction k H₁)
      ((pullShriek formalism (TypeCat.ofHom (map k H₁ φ))).obj M) := by
  rw [pullShriek_obj]
  refine (isEquivariant_iff _).2 fun g x => ?_
  have hφ : map k H₁ φ (arcAction k H₁ (g, x)) =
      arcAction k H₂ (Points.comap k φ (PowerSeries k) g, map k H₁ φ x) := by
    induction x using QuotientGroup.induction_on with | H y => ?_
    exact congrArg QuotientGroup.mk (map_mul (Points.comap k φ (LaurentSeries k)) _ y)
  have h := (isEquivariant_iff M).1 hM (Points.comap k φ (PowerSeries k) g) (map k H₁ φ x)
  rw [← hφ] at h
  exact Set.ext fun w => Set.ext_iff.1 h _

/-- The constant sheaf on the affine Grassmannian is spherical. -/
def constant (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    (formalism.IsEquivariant (arcAction k H)).FullSubcategory :=
  ⟨const _ 0, (isEquivariant_iff _).2 fun _ _ => rfl⟩

/-- **The functor between spherical categories uses `φ^!`.** For the inclusion of the trivial group
in the additive group, the inclusion of a point, it takes the constant sheaf of weight `0` to that
of weight `1`; the inverse image `φ^*` would give weight `0`. -/
theorem sphericalPull_const :
    ((sphericalPull ℚ formalism (Bialgebra.counitBialgHom ℚ ℚ[X])
      (isEquivariant_pullShriek (Bialgebra.counitBialgHom ℚ ℚ[X]))).obj (constant ℚ ℚ[X])).obj =
      const _ 1 := by
  refine (pullShriek_obj _ _).trans (funext fun x => Set.ext fun w => ?_)
  change w + (dim (AffineGrassmannian ℚ ℚ ℚ) - dim (AffineGrassmannian ℚ ℚ[X] ℚ)) = 0 ↔ w = 1
  rw [dim_of_subsingleton, dim_of_nontrivial]
  omega

variable {ι κ Λ N : Type*} [Fintype ι] [Fintype κ] [AddCommGroup Λ] [AddCommGroup N]
  {PG : RootDatum ι Λ N} {PM : RootDatum κ Λ N}

/-- **The induction functor on the spherical category uses `(q^-)^!`.** If `M` is trivial and `P^-`
and `G` are the additive group, it takes the constant sheaf of weight `0` to that of weight `-1`;
with the inverse image `(q^-)^*` the weight would be `0`. -/
theorem sphIndStar_const (bG : PG.Base) (bM : PM.Base) (cochar : N → ℚ →ₐc[ℚ] LaurentPolynomial ℚ) :
    (sphIndStar ℚ bG bM cochar formalism directImage (BialgHom.id ℚ ℚ[X])
      (Bialgebra.unitBialgHom ℚ ℚ[X])).obj (constant ℚ ℚ) = const _ (-1) := by
  have e (n : ℤ) := summand_const (leviDegreePiece ℚ ℚ bG bM cochar n)
    (TypeCat.ofHom (map ℚ ℚ[X] (Bialgebra.unitBialgHom ℚ ℚ[X])))
    (TypeCat.ofHom (map ℚ ℚ[X] (BialgHom.id ℚ ℚ[X]))) (dim_of_nontrivial _) (-n)
  refine sigma_eq (fun n y w hw => ((Set.ext_iff.1 (congrFun (e n) y) w).1 hw).2)
    ⟨0, fun y w hw => (Set.ext_iff.1 (congrFun (e 0) y) w).2 ⟨⟨y, ?_, ?_⟩, hw⟩⟩
  · induction y using QuotientGroup.induction_on with | H g => rfl
  · exact Set.mem_iUnion₂.2 ⟨0, map_zero _, 1, Subsingleton.elim _ _⟩

end Spherical

end RefinedNotions.WeightSheaf

end
