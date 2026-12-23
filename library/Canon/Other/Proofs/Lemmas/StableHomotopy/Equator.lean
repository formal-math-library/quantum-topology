import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorModel
import Canon.Other.Proofs.Lemmas.StableHomotopy.ContractionEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistLoop
import Canon.Other.Proofs.StableHomotopy.SphereClass

/-!
# The equator of the universal sphere

For a splitting at the coordinate `s = n - 1` the equator maps equivariantly to the twisted loops
of the source of the universal family of `n`-spheres: over the unit vector `v` the frame sends `s`
to `v` and fixes the other coordinates, the point of Milnor's space has the squares of the
coordinates of `v` as heights and their signs as group elements, and the loop parameter is the
component of the vector along `v`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology

/-- A number as a point of the cone on the signs: its square, over its sign. -/
def signPoint (x : ℝ) : Cone ℤˣ :=
  Cone.mk (Set.projIcc 0 1 zero_le_one (x ^ 2)) (if 0 ≤ x then 1 else -1)

theorem continuous_signPoint : Continuous signPoint := by
  have h : Continuous fun x : ℝ => Set.projIcc 0 1 zero_le_one (x ^ 2) :=
    continuous_projIcc.comp (continuous_pow 2)
  refine (Continuous.if_le
    (f' := fun x : ℝ => Cone.mk (Set.projIcc 0 1 zero_le_one (x ^ 2)) (1 : ℤˣ))
    (g' := fun x : ℝ => Cone.mk (Set.projIcc 0 1 zero_le_one (x ^ 2)) (-1 : ℤˣ))
    (Cone.continuous_mk.comp (h.prodMk continuous_const))
    (Cone.continuous_mk.comp (h.prodMk continuous_const)) continuous_const continuous_id
    fun x (hx : (0 : ℝ) = x) => ?_).congr fun x => ?_
  · subst hx
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one (0 ^ 2) = 0 from Subtype.ext (by simp)]
    exact Cone.mk_zero _ _
  · by_cases hx : 0 ≤ x <;> simp [signPoint, hx]

theorem signPoint_neg (x : ℝ) : signPoint (-x) = Cone.map ((-1 : ℤˣ) * ·) (signPoint x) := by
  unfold signPoint
  rw [neg_sq, Cone.map_mk]
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [if_pos (by linarith), if_neg (by linarith), neg_one_mul, neg_neg]
  · rw [show Set.projIcc (0 : ℝ) 1 zero_le_one (0 ^ 2) = 0 from Subtype.ext (by simp)]
    exact Cone.mk_zero _ _
  · rw [if_neg (by linarith), if_pos h.le, mul_one]

variable {k : ℕ}

/-- The coordinates of a vector, numbered from the last, extended by zeros. -/
def reversedCoord (v : Fin k → ℝ) (j : ℕ) : ℝ := if h : j < k then v (Fin.rev ⟨j, h⟩) else 0

theorem reversedCoord_cons (v : Fin k → ℝ) (j : ℕ) :
    reversedCoord (Fin.cons 0 v : Fin (k + 1) → ℝ) j = reversedCoord v j := by
  unfold reversedCoord
  by_cases h : j < k
  · rw [dif_pos h, dif_pos (by omega : j < k + 1),
      show Fin.rev (⟨j, by omega⟩ : Fin (k + 1)) = (Fin.rev ⟨j, h⟩).succ from
        Fin.ext (by simp [Fin.val_rev]; omega), Fin.cons_succ]
  · rw [dif_neg h]
    split_ifs with h'
    · rw [show Fin.rev (⟨j, h'⟩ : Fin (k + 1)) = 0 from Fin.ext (by simp [Fin.val_rev]; omega),
        Fin.cons_zero]
    · rfl

theorem height_signPoint_reversedCoord (v : UnitVector k) (j : ℕ) :
    ((Cone.height (signPoint (reversedCoord v.1 j)) : unitInterval) : ℝ) =
      reversedCoord v.1 j ^ 2 := by
  have h : reversedCoord v.1 j ^ 2 ≤ 1 := by
    unfold reversedCoord
    split_ifs with h
    · rw [sq]
      exact (Finset.single_le_sum (fun i _ => mul_self_nonneg (v.1 i)) (Finset.mem_univ _)).trans
        (le_of_eq v.2)
    · norm_num
  simp only [signPoint, Cone.height_mk]
  rw [Set.projIcc_of_mem _ ⟨sq_nonneg _, h⟩]

/-- The point of Milnor's space of the signs over a unit vector. -/
def signJoin (v : UnitVector k) : UniversalSpace ℤˣ :=
  ⟨fun j => signPoint (reversedCoord v.1 j), ⟨k, fun j hj => Subtype.ext (by
      rw [height_signPoint_reversedCoord, reversedCoord, dif_neg (by omega)]
      simp)⟩, by
    simp only [height_signPoint_reversedCoord]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range k) fun j hj => by
        simp only [Function.mem_support] at hj
        by_contra hle
        exact hj (by rw [reversedCoord, dif_neg fun h => hle (Finset.mem_coe.2
          (Finset.mem_range.2 h))]; norm_num), Finset.sum_range]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Equiv.sum_comp Fin.revPerm fun i => v.1 i ^ 2).trans ?_)
    · rw [reversedCoord, dif_pos i.2]
      rfl
    · simpa [dotProduct, sq] using v.2⟩

theorem continuous_signJoin : Continuous (signJoin : UnitVector k → UniversalSpace ℤˣ) := by
  refine Continuous.subtype_mk (continuous_pi fun j => continuous_signPoint.comp ?_) _
  unfold reversedCoord
  split_ifs
  · exact (continuous_apply _).comp continuous_subtype_val
  · exact continuous_const

theorem signJoin_raise (v : UnitVector k) : signJoin v.raise = signJoin v :=
  Subtype.ext (funext fun j => congrArg signPoint (reversedCoord_cons v.1 j))

theorem signJoin_negate (v : UnitVector k) : signJoin v.negate = (-1 : ℤˣ) • signJoin v := by
  refine Subtype.ext (funext fun j => ?_)
  rw [UniversalSpace.smul_coe]
  show signPoint (reversedCoord v.negate.1 j) = _
  rw [show reversedCoord v.negate.1 j = -reversedCoord v.1 j by
    unfold reversedCoord; split_ifs <;> simp [UnitVector.negate], signPoint_neg]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The frame that sends the coordinate `s` to a unit vector and fixes the others. -/
def lineFrame (s : ι) (v : UnitVector k) : Frame ι k :=
  ⟨fun j => if j = s then Sum.elim 0 v.1 else Sum.elim (Pi.single j 1) 0, fun i j => by
    show (if i = s then Sum.elim 0 v.1 else Sum.elim (Pi.single i 1) 0) ⬝ᵥ
      (if j = s then Sum.elim 0 v.1 else Sum.elim (Pi.single j 1) 0) = _
    by_cases hi : i = s <;> by_cases hj : j = s <;>
      simp [hi, hj, sumElim_dotProduct_sumElim, v.2, Pi.single_apply, eq_comm (a := s),
        eq_comm (a := i)]⟩

theorem continuous_lineFrame (s : ι) : Continuous (lineFrame s : UnitVector k → _) := by
  refine Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun a => ?_) _
  by_cases hj : j = s
  · simp only [if_pos hj]
    rcases a with a | a
    · exact continuous_const
    · exact (continuous_apply a).comp continuous_subtype_val
  · simp only [if_neg hj]
    exact continuous_const

theorem lineFrame_raise (s : ι) (v : UnitVector k) :
    lineFrame s v.raise = (lineFrame s v).raise := by
  refine Subtype.ext (funext fun j => funext fun a => ?_)
  by_cases hj : j = s <;> rcases a with a | a <;>
    simp only [lineFrame, Frame.raise, hj, if_true, if_false, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply]
  all_goals
    induction a using Fin.cases <;> simp [UnitVector.raise]

theorem smul_lineFrame {s : ι} {A : Matrix.orthogonalGroup ι ℝ}
    (hA : A.1 = Matrix.diagonal fun i => if i = s then -1 else 1) (v : UnitVector k) :
    A • lineFrame s v = lineFrame s v.negate := by
  refine Subtype.ext (funext fun j => ?_)
  rw [Frame.smul_coe, hA, Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp),
    Matrix.diagonal_apply_eq]
  funext a
  by_cases hj : j = s <;> rcases a with a | a <;> simp [lineFrame, hj, UnitVector.negate]

namespace StableSymmetryType

variable {P : StableSymmetryType} {n : ℕ}

/-- The coordinates of the equator: those of the sphere but `n - 1`. -/
abbrev equatorCoords (n : ℕ) : Finset ℕ := (stageCoords n 1).erase (n - 1)

namespace Splitting

variable (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The coordinate `n - 1` as a coordinate of the sphere. -/
abbrev equatorAxis : sphereCoords n := ⟨n - 1, last_mem_stageCoords hn 1⟩

/-- The coordinates of the equator and the auxiliary ones, as those of the sphere. -/
def equatorReindex (k : ℕ) : Ambient (equatorCoords n) (1 + k) ≃ₜ Ambient (sphereCoords n) k :=
  Homeomorph.piCongrLeft (Y := fun _ => ℝ)
    ((σ.contraction (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1)).ambientEquiv k)

theorem equatorReindex_ambientFun {k : ℕ} (w : Ambient (equatorCoords n) (1 + k))
    (a : equatorCoords n ⊕ Fin (1 + k)) :
    σ.equatorReindex hn k w
      ((σ.contraction (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1)).ambientFun k a) =
      w a :=
  Equiv.piCongrLeft_apply_apply (P := fun _ => ℝ)
    ((σ.contraction (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1)).ambientEquiv k) w a

theorem equatorReindex_splitFirst {k : ℕ} (b : ℝ) (w : Ambient (equatorCoords n) (1 + k)) :
    σ.equatorReindex hn (k + 1) ((splitFirst (1 + k)).symm (b, w)) =
      (splitFirst k).symm (b, σ.equatorReindex hn k w) := by
  let C := σ.contraction (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1)
  funext c
  obtain ⟨a, rfl⟩ := (C.ambientFun_bijective (k + 1)).2 c
  rw [σ.equatorReindex_ambientFun hn]
  rcases a with i | i
  · exact (σ.equatorReindex_ambientFun hn w (Sum.inl i)).symm
  · induction i using Fin.cases with
    | zero =>
      simp [ThomDatum.Contraction.ambientFun, splitFirst]
    | succ i =>
      have e := (σ.equatorReindex_ambientFun hn w (Sum.inr i)).symm
      simp only [ThomDatum.Contraction.ambientFun, Sum.elim_inr, Fin.val_succ] at e ⊢
      simp only [splitFirst, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
        Sum.elim_inr, Fin.cons_succ, Function.comp_apply]
      by_cases hi : (i : ℕ) < k
      · rw [dif_pos hi] at e
        rw [dif_pos (by omega : (i : ℕ) + 1 < k + 1), Sum.elim_inr,
          show (⟨(i : ℕ) + 1, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨i, hi⟩ from rfl, Fin.cons_succ]
        exact e
      · rw [dif_neg hi] at e
        rw [dif_neg (by omega : ¬(i : ℕ) + 1 < k + 1), Sum.elim_inl]
        exact e

/-- The point of the source of the family over a point of the equator, at a time. -/
def equatorSpherePoint {k : ℕ}
    (p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) × unitInterval) :
    (P.sphereDatum n).SpherePoint k :=
  (UniversalSpace.map (σ.signHom (last_mem_stageCoords hn 1)) (signJoin p.1.1),
    lineFrame (equatorAxis hn) p.1.1, (σ.equatorReindex hn k).onePointCongr (equatorLoopPoint p))

theorem continuous_equatorSpherePoint {k : ℕ} :
    Continuous (σ.equatorSpherePoint hn (k := k)) := by
  have h1 : Continuous
      fun p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) × unitInterval => p.1.1 :=
    continuous_fst.comp continuous_fst
  refine (((UniversalSpace.continuous_map
    (continuous_of_discreteTopology (f := σ.signHom (last_mem_stageCoords hn 1)))).comp
      (continuous_signJoin.comp h1))).prodMk (((continuous_lineFrame _).comp h1).prodMk ?_)
  exact (σ.equatorReindex hn k).onePointCongr.continuous.comp continuous_equatorLoopPoint

theorem equatorSpherePoint_collapse {k : ℕ} (v : UnitVector k)
    (y : OnePoint (Ambient (equatorCoords n) k)) (t : unitInterval) (h : t = 0 ∨ t = 1 ∨ y = ∞) :
    (Quotient.mk _ (σ.equatorSpherePoint hn ((v, y), t)) :
      Quotient ((P.sphereFibration n hn).sphereSetoid k)) =
      (P.sphereFibration n hn).sphereBase (k + 1) :=
  Quotient.sound (Or.inl ⟨by
    show (σ.equatorReindex hn k).onePointCongr (equatorLoopPoint ((v, y), t)) = ∞
    rw [equatorLoopPoint_collapse v y t h]
    rfl, rfl⟩)

/-- The loop in the source of the family over a point of the equator. -/
def equatorSpherePath {k : ℕ} (q : UnitVector k × OnePoint (Ambient (equatorCoords n) k)) :
    Path ((P.sphereFibration n hn).sphereBase (k + 1))
      ((P.sphereFibration n hn).sphereBase (k + 1)) where
  toFun t := Quotient.mk _ (σ.equatorSpherePoint hn (q, t))
  continuous_toFun := continuous_quotient_mk'.comp ((σ.continuous_equatorSpherePoint hn).comp
    (continuous_const.prodMk continuous_id))
  source' := σ.equatorSpherePoint_collapse hn _ _ _ (.inl rfl)
  target' := σ.equatorSpherePoint_collapse hn _ _ _ (.inr (.inl rfl))

theorem equatorSpherePath_infty {k : ℕ} (v : UnitVector k) :
    σ.equatorSpherePath hn (v, (∞ : OnePoint (Ambient (equatorCoords n) k))) = Path.refl _ :=
  Path.ext (funext fun t => σ.equatorSpherePoint_collapse hn v ∞ t (.inr (.inr rfl)))

theorem continuous_equatorSpherePath {k : ℕ} :
    Continuous (σ.equatorSpherePath hn (k := k)) :=
  Path.continuous_uncurry_iff.1
    (continuous_quotient_mk'.comp (σ.continuous_equatorSpherePoint hn))

/-- The loops of the equator in the source of the family, in each level. -/
def equatorUnitLevel : ∀ j, C(EquatorSpace (equatorCoords n) j,
    (twistLoop ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn))).V.space j)
  | 0 => ContinuousMap.const _
    ((twistLoop ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn))).V.base 0)
  | k + 1 => ⟨collapseLift (σ.equatorSpherePath hn (k := k)) (Path.refl _),
      continuous_collapseLift (σ.continuous_equatorSpherePath hn) (σ.equatorSpherePath_infty hn)⟩

theorem equatorSpherePath_suspend {k : ℕ} (t : unitInterval) (q : EquatorPoint (equatorCoords n) k)
    (r : unitInterval) :
    collapseLift (σ.equatorSpherePath hn) (Path.refl _)
      (suspendEquator (t, (q : OnePoint (EquatorPoint (equatorCoords n) k)))) r =
    (P.sphereFibration n hn).suspendSphereClass
      (t, σ.equatorSpherePath hn (q.1, (q.2 : OnePoint (Ambient (equatorCoords n) k))) r) := by
  obtain ⟨v, y⟩ := q
  show _ = Quotient.mk _ ((P.sphereDatum n).suspendSpherePoint (t, σ.equatorSpherePoint hn _))
  rcases intervalChart_cases t with rfl | rfl | ⟨b, rfl⟩
  · rw [suspendEquator_collapse _ _ (.inl rfl)]
    exact Quotient.sound (Or.inl ⟨rfl, suspendVector_collapse _ _ _ (.inl rfl)⟩)
  · rw [suspendEquator_collapse _ _ (.inr (.inl rfl))]
    exact Quotient.sound (Or.inl ⟨rfl, suspendVector_collapse _ _ _ (.inr (.inl rfl))⟩)
  simp only [suspendEquator, collapseLift_coe, suspendVector_chart, pairPoint_coe]
  refine congrArg (Quotient.mk _) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact congrArg (UniversalSpace.map _) (signJoin_raise v)
  · exact lineFrame_raise _ v
  show (σ.equatorReindex hn (k + 1)).onePointCongr (equatorLoopPoint ((v.raise, _), r)) =
    suspendVector k (intervalChart b, (σ.equatorReindex hn k).onePointCongr (equatorLoopPoint _))
  rcases intervalChart_cases r with rfl | rfl | ⟨a, rfl⟩
  · rw [equatorLoopPoint_collapse _ _ _ (.inl rfl), equatorLoopPoint_collapse _ _ _ (.inl rfl)]
    exact (suspendVector_collapse _ _ _ (.inr (.inr rfl))).symm
  · rw [equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl)),
      equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl))]
    exact (suspendVector_collapse _ _ _ (.inr (.inr rfl))).symm
  · simp [equatorLoopPoint, suspendVector_chart, equatorShear_raise,
      σ.equatorReindex_splitFirst hn]

/-- The loops of the equator in the source of the family of spheres. -/
def equatorUnitHom : (equatorSpectrum (equatorCoords n)).V ⟶
    (twistLoop ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn))).V where
  app := σ.equatorUnitLevel hn
  map_base j := by rcases j with _ | k <;> rfl
  comm j t := by
    rcases j with _ | k
    · intro _
      exact ((twistLoop ((P.sphereFibration n hn).borelSource
        (σ.sphereSymmetry hn))).V.structureMap_collapse 0 t _ (.inr (.inr rfl))).symm
    · intro p
      refine Path.ext (funext fun r => ?_)
      induction (p : OnePoint (EquatorPoint (equatorCoords n) k)) using OnePoint.rec with
      | infty =>
        exact (((P.sphereFibration n hn).sphereSource.structureMap_collapse (k + 1) t _
          (.inr (.inr rfl)))).symm
      | coe q => exact σ.equatorSpherePath_suspend hn t q r

theorem equatorSpherePath_flip {k : ℕ} (q : EquatorPoint (equatorCoords n) k) (r : unitInterval) :
    collapseLift (σ.equatorSpherePath hn) (Path.refl _)
      (equatorFlip (q : OnePoint (EquatorPoint (equatorCoords n) k))) r =
    (P.sphereFibration n hn).smulSphereClass (σ.sphereSymmetry hn (Multiplicative.ofAdd 1))
      (σ.equatorSpherePath hn (q.1, (q.2 : OnePoint (Ambient (equatorCoords n) k)))
        (unitInterval.symm r)) := by
  have hg : (σ.sphereSymmetry hn (Multiplicative.ofAdd 1) : P.extended (sphereCoords n) n) =
      σ.signHom (last_mem_stageCoords hn 1) (-1) := by
    show σ.signHom _ ((MulEquiv.ofBijective signToTwo
      ⟨signToTwo_injective, signToTwo_surjective⟩).symm (Multiplicative.ofAdd 1)) = _
    congr 1
    refine (MulEquiv.symm_apply_eq _).2 ?_
    decide
  obtain ⟨v, y⟩ := q
  refine congrArg (Quotient.mk _) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show UniversalSpace.map _ (signJoin v.negate) = _ • UniversalSpace.map _ (signJoin v)
    rw [hg, signJoin_negate, UniversalSpace.map_smul]
  · show lineFrame _ v.negate = _ • lineFrame _ v
    rw [hg]
    refine (smul_lineFrame ?_ v).symm
    rw [σ.coe_extendedRho_signHom]
    congr 1
    funext i
    simp [Subtype.ext_iff]
  · exact congrArg (σ.equatorReindex hn k).onePointCongr
      (congrArg (fun p => p r) (equatorPath_flip (v, y)))

theorem equatorInvolution_comp_equatorUnitHom :
    equatorInvolution (equatorCoords n) ≫ σ.equatorUnitHom hn =
      σ.equatorUnitHom hn ≫
        (Spectrum.loopMap ((P.sphereFibration n hn).sphereSmulHom
          (σ.sphereSymmetry hn (Multiplicative.ofAdd 1))) ≫
          (P.sphereFibration n hn).sphereSource.reverse) := by
  refine Spectrum.Hom.ext (funext fun j => ContinuousMap.ext ?_)
  rcases j with _ | k
  · intro _; exact Path.ext (funext fun _ => rfl)
  · intro p
    refine Path.ext (funext fun r => ?_)
    induction (p : OnePoint (EquatorPoint (equatorCoords n) k)) using OnePoint.rec with
    | infty => exact (((P.sphereFibration n hn).sphereSmulHom _).map_base (k + 1)).symm
    | coe q => exact σ.equatorSpherePath_flip hn q r

/-- The unit of the equator: its equivariant map to the twisted loops of the source of the family
of spheres. -/
def equatorUnit : equatorSpectrum (equatorCoords n) ⟶
    twistLoop ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn)) where
  hom := σ.equatorUnitHom hn
  comm g := by
    have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz g.toAdd with hg | hg
    · obtain rfl : g = 1 := hg
      rw [map_one, map_one]
      exact (Category.id_comp (σ.equatorUnitHom hn)).trans
        (Category.comp_id (σ.equatorUnitHom hn)).symm
    · obtain rfl : g = Multiplicative.ofAdd 1 := hg
      exact σ.equatorInvolution_comp_equatorUnitHom hn

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
