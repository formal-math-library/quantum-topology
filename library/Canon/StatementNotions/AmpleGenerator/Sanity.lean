import Canon.Lemmas.Supplements.BasicLineBundle.PositiveGenerator
import Canon.Lemmas.FurtherNotions.AmpleGeneratorUnique
import Canon.Lemmas.StatementNotions.AmpleGenerator.FunctionBundle
import Canon.Lemmas.StatementNotions.AmpleGenerator.ManyPoints
import Canon.Lemmas.StatementNotions.AmpleGenerator.OnePoint
import Canon.Lemmas.StatementNotions.AmpleGenerator.OpenPart
import Canon.Lemmas.StatementNotions.AmpleGenerator.PlaneVector.ModuliSpace
import Canon.Lemmas.StatementNotions.AmpleGenerator.SignCharacter
import Canon.StatementNotions.AmpleGenerator
import Canon.Lemmas.StatementNotions.AmpleGenerator.FirstPointModule

/-!
# Tests for ample generators

* On the stack that a scheme represents, with the points of a subscheme as semistable objects, an
  ample generator is a line bundle that generates the Picard group, is ample on the subscheme and
  has a positive power with a section.  The subscheme has to be open and not empty.
* On the projective line the ample generators are the line bundles isomorphic to `𝒪(1)`. Its square
  and its dual are none.
* The dual is none either if only the points of an affine chart, where it is ample, are semistable.
* On infinitely many points the structure sheaf is an ample generator if one of them is semistable,
  but not if all are. Its direct image from the semistable point is none.
* It is none on the dual numbers if the points in the closed point or no points are semistable.
* The sign character of the trivial double coverings is an ample generator, although only its square
  comes from the moduli space.
* On the quotient of affine space by scaling, the bundle of linear functions is an ample generator
  if the points other than the origin are semistable. Their moduli space is projective space.
* On the projective line and on this quotient the ample generator does not depend on the choice of
  the semistable points.
* Semistable objects with the same image in the moduli space need not be isomorphic. Let a section
  of a bundle of rank two with `n + 1` sections of the determinant be semistable if these have no
  common zeros. Then there is an ample generator, and the moduli space is projective space, but
  there are semistable objects that are S-equivalent and not isomorphic.
* On the stack of bundles of a simple simply connected complex group on a curve it is the positive
  generator of the group of line bundles, a root of determinants of cohomology.
-/

namespace StatementNotions.AmpleGeneratorSanity

universe u

open CategoryTheory AlgebraicGeometry StackModule

open Scheme.Modules (tensorPower) in
/-- **The points of a scheme:** a line bundle is an ample generator exactly if it generates the
Picard group, the semistable points form a non-empty open subscheme on which it is ample, and it has
a positive power with a non-zero section. -/
theorem isAmpleGenerator_pointsIn_iff {k : Type u} [Field k]
    {U X : Over (Spec (CommRingCat.of k))} (j : U ⟶ X) [Mono j] {L : StackModule (Over.forget X)}
    (hL : L.IsLineBundle) : IsAmpleGenerator (pointsIn j) L ↔
      Subgroup.zpowers (universalClass hL) = ⊤ ∧ Nonempty U.left ∧ IsOpenImmersion j.left ∧
        IsAmple (L.obj (Over.mk j)) ∧
          ∃ m > 0, ∃ s : Γ(tensorPower (L.obj (Over.mk (𝟙 X))) m, ⊤), s ≠ 0 :=
  (and_iff_right hL).trans <| and_congr (forall_exists_iso_tensorPow_iff hL) <|
    and_congr (exists_pointsIn_iff j) <| and_congr (exists_opens_pointsIn_iff j) <|
      (exists_isModuliSpace_iff j hL).trans <| and_congr_right fun _ => exists_congr fun m =>
        and_congr_right fun _ => sections_tensorPow_ne_bot_iff L m

section ProjectiveLine

variable (k : Type) [Field k]

/-- **On the projective line `𝒪(1)` is an ample generator.** -/
theorem isAmpleGenerator_twistOne :
    IsAmpleGenerator (pointsIn (𝟙 (projectiveLine k))) (twistOne k) :=
  (isAmpleGenerator_pointsIn_iff (𝟙 _) (isLineBundle_twistOne k)).2 ⟨zpowers_twistOne k,
    inferInstance, inferInstanceAs (IsOpenImmersion (𝟙 _)), isAmple_twistOne k,
    @IsAmple.exists_ne_zero _ _ (nonempty_projectiveLine k) (isAmple_twistOne k)⟩

/-- **The dual of `𝒪(1)` generates the Picard group, but it is no ample generator.** -/
theorem not_isAmpleGenerator_dualTwistOne :
    ¬ IsAmpleGenerator (pointsIn (𝟙 (projectiveLine k))) (dualTwistOne k) := fun h =>
  not_isAmple_dualTwistOne k
    ((isAmpleGenerator_pointsIn_iff (𝟙 _) (isLineBundle_dualTwistOne k)).1 h).2.2.2.1

/-- **On the projective line every ample generator is isomorphic to `𝒪(1)`.** -/
theorem nonempty_iso_twistOne {L : StackModule (Over.forget (projectiveLine k))}
    (h : IsAmpleGenerator (pointsIn (𝟙 (projectiveLine k))) L) : Nonempty (L ≅ twistOne k) := by
  obtain ⟨hgen, -, -, hample, -⟩ := (isAmpleGenerator_pointsIn_iff (𝟙 _) h.1).1 h
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (zpowers_twistOne k ▸ Subgroup.mem_top
    (universalClass h.1))
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hgen ▸ Subgroup.mem_top
    (universalClass (isLineBundle_twistOne k)))
  have h1 : n * m = 1 := injective_zpow_twistOne k <| by
    simp only [zpow_mul, hn, hm, zpow_one]
  obtain rfl | rfl := Int.eq_one_or_neg_one_of_mul_eq_one h1
  · exact (universalClass_eq_iff _ _).1 (hn.symm.trans (zpow_one _))
  · rw [zpow_neg_one, ← universalClass_dualTwistOne, universalClass_eq_iff] at hn
    obtain ⟨e⟩ := hn
    exact (not_isAmple_dualTwistOne k
      (isAmple_of_iso hample (isoApp e.symm _))).elim

/-- **The choice of the semistable points does not matter:** an ample generator on the projective
line is isomorphic to `𝒪(1)`, whichever points are semistable. -/
theorem nonempty_iso_twistOne_of_isAmpleGenerator {P : ObjectProperty (Over (projectiveLine k))}
    {L : StackModule (Over.forget (projectiveLine k))} (h : IsAmpleGenerator P L) :
    Nonempty (L ≅ twistOne k) := by
  have h₁ := isLineBundle_twistOne k
  have hd := isLineBundle_dualTwistOne k
  refine FurtherNotions.nonempty_iso_of_isAmpleGenerator (isAmpleGenerator_twistOne k) h hd ?_
    fun m hm => sections_dualTwistOne_eq_bot k hm
  rw [← universalClass_eq_iff (hd.tensor h₁) (h₁.tensorPow 0), universalClass_tensor hd h₁,
    universalClass_tensorPow h₁, universalClass_dualTwistOne, inv_mul_cancel, pow_zero]

/-- The square of `𝒪(1)` is no ample generator. -/
theorem not_isAmpleGenerator_tensorPow :
    ¬ IsAmpleGenerator (pointsIn (𝟙 (projectiveLine k))) ((twistOne k).tensorPow 2) := fun h => by
  have h1 := (universalClass_eq_iff h.1 (isLineBundle_twistOne k)).2 (nonempty_iso_twistOne k h)
  rw [universalClass_tensorPow (isLineBundle_twistOne k), ← zpow_natCast] at h1
  exact absurd (injective_zpow_twistOne k (h1.trans (zpow_one _).symm)) (by decide)

/-- **The projective line has one ample generator.** It is ample, every other one is isomorphic to
it, whichever points are semistable, and neither its square nor its inverse is one. -/
theorem exists_isAmpleGenerator_projectiveLine :
    ∃ L : StackModule (Over.forget (projectiveLine k)),
      IsAmpleGenerator ⊤ L ∧ IsAmple (L.obj (Over.mk (𝟙 _))) ∧
        (∀ (P : ObjectProperty (Over (projectiveLine k))) (L' : StackModule _),
          IsAmpleGenerator P L' → Nonempty (L' ≅ L)) ∧
        ¬ IsAmpleGenerator ⊤ (L.tensorPow 2) ∧
          ∃ L' : StackModule (Over.forget (projectiveLine k)),
            Nonempty (L'.tensor L ≅ L.tensorPow 0) ∧ ¬ IsAmpleGenerator ⊤ L' := by
  have h : pointsIn (𝟙 (projectiveLine k)) = ⊤ := by
    ext y
    exact iff_of_true ⟨Over.mkIdTerminal.from y⟩ trivial
  have h₁ := isLineBundle_twistOne k
  have hd := isLineBundle_dualTwistOne k
  refine ⟨twistOne k, h ▸ isAmpleGenerator_twistOne k, isAmple_twistOne k,
    fun P L' => nonempty_iso_twistOne_of_isAmpleGenerator k, h ▸ not_isAmpleGenerator_tensorPow k,
    dualTwistOne k, ?_, h ▸ not_isAmpleGenerator_dualTwistOne k⟩
  rw [← universalClass_eq_iff (hd.tensor h₁) (h₁.tensorPow 0), universalClass_tensor hd h₁,
    universalClass_tensorPow h₁, universalClass_dualTwistOne, inv_mul_cancel, pow_zero]

/-- **Sections on the whole stack matter:** if only the points of an affine chart are semistable,
then the dual of `𝒪(1)` is ample on their moduli space, the chart, but it is no ample generator,
because its positive powers have no sections. -/
theorem not_isAmpleGenerator_dualTwistOne_chart :
    IsAmple ((dualTwistOne k).obj (Over.mk (chartInclusion k))) ∧
      ¬ IsAmpleGenerator (pointsIn (chartInclusion k)) (dualTwistOne k) := by
  refine ⟨isAmple_dualTwistOne_chart k, ?_⟩
  rintro ⟨-, -, -, -, M, m, N, -, hm, hs, -⟩
  exact hs (sections_dualTwistOne_eq_bot k hm)

end ProjectiveLine

section ManyPoints

variable (k : Type) [Field k]

/-- **The semistable objects matter:** on infinitely many points the structure sheaf is an ample
generator if one of them is semistable. -/
theorem isAmpleGenerator_trivialBundle :
    IsAmpleGenerator (pointsIn (firstPoint k)) (trivialBundle (manyPoints k)) :=
  (isAmpleGenerator_pointsIn_iff (firstPoint k) (isLineBundle_trivialBundle _)).2
    ⟨Subsingleton.elim _ _, inferInstanceAs (Nonempty (Spec _)), inferInstance,
      isAmple_trivialBundle_obj _ (inferInstanceAs (IsAffine (Spec _))), 1, one_pos,
      (sections_tensorPow_ne_bot_iff _ 1).1
        sections_trivialBundle_ne_bot⟩

/-- **Ampleness matters:** the structure sheaf is none if all of the points are semistable, because
their moduli space is not quasi-compact. -/
theorem not_isAmpleGenerator_trivialBundle :
    ¬ IsAmpleGenerator (pointsIn (𝟙 (manyPoints k))) (trivialBundle (manyPoints k)) := fun h =>
  not_compactSpace_manyPoints k ((isAmpleGenerator_pointsIn_iff (𝟙 _) h.1).1 h).2.2.2.1.2.1

/-- **It has to be a line bundle at all points:** the direct image of the structure sheaf of the
semistable point is none, although it is the structure sheaf there, all line bundles are trivial and
it has a section. -/
theorem not_isAmpleGenerator_firstPointModule :
    Nonempty ((firstPointModule k).obj (Over.mk (firstPoint k)) ≅
        Scheme.Modules.structureModule (Spec (CommRingCat.of k))) ∧
      ¬ IsAmpleGenerator (pointsIn (firstPoint k)) (firstPointModule k) :=
  ⟨nonempty_firstPointModule_obj_iso k, fun h => not_isLineBundle_firstPointModule k h.1⟩

end ManyPoints

section OnePoint

variable (k : Type) [Field k]

/-- **The semistable objects have to be open:** the closed point of the dual numbers is not, so the
structure sheaf is no ample generator if the points in it are semistable. -/
theorem not_isAmpleGenerator_closedPoint :
    ¬ IsAmpleGenerator (pointsIn (pointToDualNumbers k)) (trivialBundle (dualNumbers k)) := fun h =>
  not_isOpenImmersion_pointToDualNumbers k ((isAmpleGenerator_pointsIn_iff _ h.1).1 h).2.2.1

/-- **There have to be some:** nothing is an ample generator if no point is semistable. -/
theorem not_isAmpleGenerator_empty : ¬ IsAmpleGenerator
    (pointsIn (emptyInclusion (dualNumbers k))) (trivialBundle (dualNumbers k)) :=
  fun ⟨_, _, ⟨_, ⟨f⟩, ⟨x⟩⟩, _⟩ => isEmptyElim (α := (∅ : Scheme)) (f.left.left x)

end OnePoint

/-- **Only a power need come from the moduli space:** the sign character of the trivial double
coverings is an ample generator, but it is not itself the inverse image of a module on the moduli
space. -/
theorem isAmpleGenerator_signCharacter (k : Type u) [Field k] [NeZero (2 : k)] :
    IsAmpleGenerator (⊤ : ObjectProperty (TrivialCovering k)) (signCharacter k) ∧
      ∀ (M : Limits.Cocone ((⊤ : ObjectProperty (TrivialCovering k)).ι ⋙ coveringBase k))
        (N : M.pt.left.Modules), IsEmpty (ofScheme M.ι.app M.w N ≅
          (signCharacter k).pullback (⊤ : ObjectProperty (TrivialCovering k)).ι) :=
  ⟨⟨isLineBundle_signCharacter k,
    fun _ h => (exists_iso_tensorPow_signCharacter h).imp fun _ => Or.inl,
    ⟨pointCovering k, trivial, inferInstanceAs (Nonempty (Spec _))⟩,
    fun _ => ⟨⊤, fun _ => iff_of_true trivial rfl⟩, exists_isModuliSpace_signCharacter k⟩,
    isEmpty_ofScheme_iso_signCharacter⟩

section Quotient

open ScaledFunction

variable (k : Type) [Field k] (n : ℕ)

/-- **The quotient of affine space by scaling:** the tuples of `n + 1` functions, read up to units,
are its families of points. If those without common zeros are semistable, then projective space is
the moduli space, and the bundle whose sections are the linear functions is an ample generator. -/
theorem isAmpleGenerator_functionBundle :
    IsAmpleGenerator (withoutCommonZeros k n) (functionBundle k n) :=
  ⟨isLineBundle_functionBundle k n, fun _ hL => exists_iso_tensorPow hL, exists_withoutCommonZeros,
    exists_opens_withoutCommonZeros, toProjectiveSpace k n, 1,
    (projectiveSpaceChartData n k).twist 1, isModuliSpace_toProjectiveSpace, one_pos,
    sections_functionBundle_ne_bot k n, isAmple_twist _ one_pos, nonempty_ofScheme_iso k n⟩

/-- The bundle is none if all tuples are semistable: the units act on the values of its positive
powers at the origin, so these do not come from a scheme. -/
theorem not_isAmpleGenerator_functionBundle :
    ¬ IsAmpleGenerator (⊤ : ObjectProperty (ScaledFunction k (Fin (n + 1)))) (functionBundle k n) :=
  fun ⟨_, _, _, _, M, _, N, _, hm, _, _, ⟨i⟩⟩ => (isEmpty_ofScheme_iso hm.ne' M N).false i

/-- **Here too the choice of the semistable tuples does not matter:** an ample generator is
isomorphic to the bundle of linear functions. -/
theorem nonempty_iso_functionBundle {P : ObjectProperty (ScaledFunction k (Fin (n + 1)))}
    {L : StackModule (toBase (k := k) (ι := Fin (n + 1)))} (h : IsAmpleGenerator P L) :
    Nonempty (L ≅ functionBundle k n) := by
  have hc := hasCocycle_functionBundle k n
  have hd := hasCocycle_ofCocycle (π := toBase (k := k) (ι := Fin (n + 1))) (fun f => f.unit)
    fun f g => rfl
  refine FurtherNotions.nonempty_iso_of_isAmpleGenerator (isAmpleGenerator_functionBundle k n) h
    hd.isLineBundle (((hd.tensor hc).congr fun f => ?_).nonempty_iso (hc.tensorPow 0))
    fun m hm => FurtherNotions.sections_eq_bot_of_hasCocycle (hd.tensorPow m) hm fun f => rfl
  exact f.unit.mul_inv.trans (pow_zero _).symm

end Quotient

section PlaneVector

open PlaneVector

variable (k : Type) [Field k] (n : ℕ)

/-- **Sections of bundles of rank two:** on the stack of vectors in the plane with `n + 1` sections
of the determinant, let those be semistable whose sections have no common zeros. Then projective
space is the moduli space, and the bundle that `𝒪(1)` gives on the stack is an ample generator. -/
theorem isAmpleGenerator_determinantBundle :
    IsAmpleGenerator (semistable k n) (determinantBundle k n) :=
  ⟨(hasCocycle_determinantBundle k n).isLineBundle, fun _ hL => exists_iso_tensorPow hL,
    ScaledFunction.exists_withoutCommonZeros.imp' withZero fun _ h => h,
    fun b => (ScaledFunction.exists_opens_withoutCommonZeros b.toScaledFunction).imp
      fun _ h _ f => h (toScaled.map f), toProjective k n, 1,
    (projectiveSpaceChartData n k).twist 1, isModuliSpace_toProjective, one_pos,
    sections_determinantBundle_ne_bot k n, isAmple_twist _ one_pos, nonempty_ofScheme_iso k n⟩

variable {k} in
/-- **Strictly semistable objects:** over every field there are semistable objects that are not
isomorphic, although they are S-equivalent, so that they have the same image in projective space. -/
theorem exists_isSEquivalent_isEmpty_iso {K : Type} [Field K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) :
    ∃ x y : CostructuredArrow ((semistable k n).ι ⋙ PlaneVector.toBase) (Over.mk b),
      IsIso x.hom ∧ IsIso y.hom ∧ IsSEquivalent x y ∧ IsEmpty (x ≅ y) := by
  let a : (semistable k n).FullSubcategory := ⟨⟨ScaledFunction.fieldPoint b 1, 1⟩,
    top_unique (le_iSup_of_le 0 (Scheme.basicOpen_of_isUnit _ isUnit_one).ge)⟩
  let x : CostructuredArrow ((semistable k n).ι ⋙ PlaneVector.toBase) (Over.mk b) :=
    CostructuredArrow.mk (Y := a) (𝟙 (Over.mk b))
  have hx : IsIso x.hom := inferInstanceAs (IsIso (𝟙 (Over.mk b)))
  refine ⟨x, zeroPoint x, hx, hx, isSEquivalent_zeroPoint withoutCommonZeros_of_hom x,
    ⟨fun e => ?_⟩⟩
  have h : (1 : Γ(Spec (CommRingCat.of K), ⊤)) = 0 := (map_one _).symm.trans
    ((e.inv.left.hom.pull_vec 0).trans (congrFun (Matrix.mulVec_zero _) 0))
  exact one_ne_zero h

end PlaneVector

section Bundles

open ClassicalLanglands HopfAlgebra LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type}
  [CommRing A] [HopfAlgebra ℂ A] {n : ℕ} {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
  [CompactSpace K] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤]
  [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {φ : 𝔤 →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
  (hK : IsSimplyConnectedCompactForm (K.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) φ)
  {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} (hκ : IsComplexification κ)
  {L : StackModule (Bun.toBase (C := X)
    (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}

include hK hκ

/-- **The positive generator:** let `G` be the complexification of a simple simply connected compact
group. A line bundle on the stack of `G`-bundles on a curve is the ample generator exactly if it
generates the group of line bundles and a positive power of it has a non-zero section. -/
theorem isAmpleGenerator_bun_iff : IsAmpleGenerator Bun.IsSemistable L ↔ L.IsLineBundle ∧
    (∀ M : StackModule _, M.IsLineBundle → ∃ m : ℕ, Nonempty (M ≅ L.tensorPow m) ∨
      Nonempty (M.tensor (L.tensorPow m) ≅ L.tensorPow 0)) ∧
        ∃ m, 0 < m ∧ (L.tensorPow m).sections ≠ ⊥ :=
  Supplements.isAmpleGenerator_iff_sections_ne_bot hK hκ

/-- **The determinant of cohomology:** this is so exactly if, for every representation `V` with
Dynkin index `m`, the `m`-th power of the line bundle is inverse to the determinant of cohomology of
the bundles with fibre `V`. -/
theorem isAmpleGenerator_bun_iff_normalisedDet
    {b : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A)}
    {T : LieSubalgebra ℂ (HopfAlgebra.PointDerivation ℂ A)} (hb : T.IsLongRootNormalized b) :
    IsAmpleGenerator Bun.IsSemistable L ↔ L.IsLineBundle ∧
      ∀ (V : FDComod.{0, 0} ℂ A) (m : ℕ), V.traceForm = m • b → Nonempty ((L.tensorPow m).tensor
        (Bun.normalisedDet V (Scheme.Modules.structureModule X.left)) ≅
          const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of ℂ)))) :=
  Supplements.isAmpleGenerator_iff_isDeterminantRoot hK hκ hb

end Bundles

end StatementNotions.AmpleGeneratorSanity
