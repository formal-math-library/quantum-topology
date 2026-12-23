import Canon.Lemmas.Topology.TwoSidedBarContinuousSMul
import Canon.Lemmas.Topology.TwoSidedBarUniversal
import Canon.Lemmas.Topology.TwoSidedBarWeight
import Canon.Topology.HomotopyOrbitSpace
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Tests for the Borel construction `EG ×_G X`

The classes of `EG ×_G X` are the orbits of the diagonal action, and the map from `EG × X` is an
open quotient map. Over a point of `BG`, the Borel construction has a copy of `X`. For a
one-point space it is the orbit space `BG = EG / G`, the classifying space of `G`, which is not
a point when `G` is not trivial; for a trivial action it is `BG × X`; for the action of `G` on
itself by left translation it is `EG`, a contractible space; for the trivial group it is `X`.
-/

namespace MulAction

open CategoryTheory TwoSidedBar Topology

universe u

section Classes

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X]

/-- Two pairs have the same class in `EG ×_G X` exactly when one is a translate of the other
under the diagonal action. -/
theorem homotopyOrbitSpace_mk_eq_mk_iff {p p' : (EG G).V} {x x' : X} :
    @Eq (homotopyOrbitSpace G X) (homotopyOrbitSpace.mk p x) (homotopyOrbitSpace.mk p' x') ↔
      ∃ g : G, TopCat.Hom.hom ((EG G).ρ g) p = p' ∧ g • x = x' := by
  constructor
  · intro h
    have key : ∀ a b : (EG G).V × X, Relation.EqvGen (homotopyOrbitSpace.Rel G X) a b →
        ∃ g : G, TopCat.Hom.hom ((EG G).ρ g) a.1 = b.1 ∧ g • a.2 = b.2 := by
      intro a b hab
      induction hab with
      | rel a b h =>
        obtain ⟨g, rfl⟩ := h
        exact ⟨g, rfl, rfl⟩
      | refl a => exact ⟨1, one_smul G (show TwoSidedBar G G PUnit.{u + 1} from a.1),
          one_smul _ _⟩
      | symm a b _ ih =>
        obtain ⟨g, h1, h2⟩ := ih
        refine ⟨g⁻¹, ?_, by rw [← h2, inv_smul_smul]⟩
        rw [← h1]
        exact inv_smul_smul g (show TwoSidedBar G G PUnit.{u + 1} from a.1)
      | trans a b c _ _ ih1 ih2 =>
        obtain ⟨g, h1, h2⟩ := ih1
        obtain ⟨k, k1, k2⟩ := ih2
        refine ⟨k * g, ?_, by rw [mul_smul, h2, k2]⟩
        rw [← k1, ← h1]
        exact mul_smul k g (show TwoSidedBar G G PUnit.{u + 1} from a.1)
    exact key (p, x) (p', x') (Quot.eqvGen_exact h)
  · rintro ⟨g, rfl, rfl⟩
    exact Quot.sound ⟨g, rfl⟩

/-- The diagonal translates of a pair have the same class: `[g • p, g • x] = [p, x]`. -/
theorem homotopyOrbitSpace_mk_smul (g : G) (p : (EG G).V) (x : X) :
    @Eq (homotopyOrbitSpace G X)
      (homotopyOrbitSpace.mk (TopCat.Hom.hom ((EG G).ρ g) p) (g • x))
      (homotopyOrbitSpace.mk p x) :=
  (homotopyOrbitSpace_mk_eq_mk_iff.2 ⟨g, rfl, rfl⟩).symm

/-- Every point of `EG ×_G X` is the class of a pair. -/
theorem homotopyOrbitSpace_exists_mk (c : homotopyOrbitSpace G X) :
    ∃ (p : (EG G).V) (x : X), c = homotopyOrbitSpace.mk p x :=
  Quot.inductionOn c fun q => ⟨q.1, q.2, rfl⟩

/-- The fibre of `EG ×_G X` over the class of `p` in `BG` is a copy of `X`: the classes
`[p, x]` for distinct `x` are distinct. -/
theorem homotopyOrbitSpace_mk_injective (p : (EG G).V) :
    @Function.Injective X (homotopyOrbitSpace G X) (homotopyOrbitSpace.mk p) := by
  intro x x' h
  obtain ⟨g, hg, rfl⟩ := homotopyOrbitSpace_mk_eq_mk_iff.1 h
  rw [eq_one_of_smul_eq hg, one_smul]

/-- The map from `EG × X` to `EG ×_G X` is a quotient map. -/
theorem homotopyOrbitSpace_isQuotientMap_mk :
    @IsQuotientMap ((EG G).V × X) (homotopyOrbitSpace G X) _ _
      fun q => homotopyOrbitSpace.mk q.1 q.2 :=
  isQuotientMap_quot_mk

/-- The quotient map of the diagonal action is open when the elements of `G` act
continuously on `X`. -/
theorem homotopyOrbitSpace.isOpenMap_quotMk [ContinuousConstSMul G X] :
    IsOpenMap (Quot.mk (homotopyOrbitSpace.Rel G X)) := by
  intro U hU
  refine isOpen_coinduced.2 ?_
  have : Quot.mk (homotopyOrbitSpace.Rel G X) ⁻¹' (Quot.mk (homotopyOrbitSpace.Rel G X) '' U) =
      ⋃ g : G, (fun q : (EG G).V × X => (TopCat.Hom.hom ((EG G).ρ g) q.1, g • q.2)) ⁻¹' U := by
    ext q
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q', hU', h⟩
      obtain ⟨g, h1, h2⟩ := homotopyOrbitSpace_mk_eq_mk_iff.1
        (show @Eq (homotopyOrbitSpace G X) (homotopyOrbitSpace.mk q.1 q.2)
          (homotopyOrbitSpace.mk q'.1 q'.2) from h.symm)
      refine ⟨g, ?_⟩
      rw [h1, h2]
      exact hU'
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, homotopyOrbitSpace_mk_smul g q.1 q.2⟩
  rw [this]
  exact isOpen_iUnion fun g => hU.preimage
    (((TopCat.Hom.hom ((EG G).ρ g)).continuous.comp continuous_fst).prodMk
      (continuous_snd.const_smul g))

/-- When the elements of `G` act continuously on `X`, the map from `EG × X` to `EG ×_G X` is
open. -/
theorem homotopyOrbitSpace_isOpenMap_mk [ContinuousConstSMul G X] :
    @IsOpenMap ((EG G).V × X) (homotopyOrbitSpace G X) _ _
      fun q => homotopyOrbitSpace.mk q.1 q.2 :=
  homotopyOrbitSpace.isOpenMap_quotMk

end Classes

section Values

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a one-point space the Borel construction is the orbit space `BG = EG / G`. -/
theorem homotopyOrbitSpace_punit_nonempty_homeomorph :
    Nonempty (homotopyOrbitSpace G PUnit.{u + 1} ≃ₜ
      orbitRel.Quotient G (TwoSidedBar G G PUnit.{u + 1})) := by
  refine ⟨{ toFun := Quot.lift (fun q => Quotient.mk'' q.1) ?_
            invFun := Quotient.lift (fun p => homotopyOrbitSpace.mk p PUnit.unit) ?_
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · rintro a b ⟨g, rfl⟩
    exact (Quotient.sound' (mem_orbit (show TwoSidedBar G G PUnit.{u + 1} from a.1) g)).symm
  · rintro a b h
    obtain ⟨g, rfl⟩ := h
    exact homotopyOrbitSpace_mk_smul g b PUnit.unit
  · intro c
    induction c using Quot.inductionOn
    rfl
  · intro c
    induction c using Quotient.inductionOn'
    rfl
  · exact continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_fst)
  · exact Continuous.quotient_lift
      (homotopyOrbitSpace_isQuotientMap_mk.continuous.comp
        (continuous_id.prodMk continuous_const)) _

/-- For a one-point space the Borel construction is the classifying space of `G`, the orbit
space of its universal space: a homeomorphism carries the class of the point `s` of the simplex
`(1, g_1, …, g_n)` of `EG` to the point `s` of the simplex `[g_1 | ⋯ | g_n]`. -/
theorem homotopyOrbitSpace_punit_exists_homeomorph_classifyingSpace :
    ∃ e : homotopyOrbitSpace G PUnit.{u + 1} ≃ₜ ClassifyingSpace G,
      ∀ {n : ℕ} (gs : Fin n → G) (s : stdSimplex ℝ (Fin (n + 1))),
        e (homotopyOrbitSpace.mk (TwoSidedBar.mk (1, gs, PUnit.unit) s) PUnit.unit) =
          ClassifyingSpace.bar gs s := by
  have hsymm : ∀ (g : G) (y : UniversalSpace G),
      (homeomorphUniversalSpace (G := G)).symm (g • y) =
        g • (homeomorphUniversalSpace (G := G)).symm y := fun g y => by
    rw [Homeomorph.symm_apply_eq, homeomorphUniversalSpace_smul, Homeomorph.apply_symm_apply]
  refine ⟨{ toFun := Quot.lift
              (fun q => ClassifyingSpace.proj G (homeomorphUniversalSpace q.1)) ?_
            invFun := Quotient.lift (fun y => homotopyOrbitSpace.mk
              ((homeomorphUniversalSpace (G := G)).symm y) PUnit.unit) ?_
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun {n} gs s => ?_⟩
  · rintro a b ⟨g, rfl⟩
    change ClassifyingSpace.proj G (homeomorphUniversalSpace a.1) =
      ClassifyingSpace.proj G (homeomorphUniversalSpace
        (g • (show TwoSidedBar G G PUnit.{u + 1} from a.1)))
    rw [homeomorphUniversalSpace_smul]
    exact (Quotient.sound' (mem_orbit (homeomorphUniversalSpace a.1) g)).symm
  · rintro a b h
    obtain ⟨g, rfl⟩ := h
    change homotopyOrbitSpace.mk ((homeomorphUniversalSpace (G := G)).symm (g • b)) PUnit.unit =
      homotopyOrbitSpace.mk ((homeomorphUniversalSpace (G := G)).symm b) PUnit.unit
    rw [hsymm]
    exact homotopyOrbitSpace_mk_smul g _ PUnit.unit
  · intro c
    induction c using Quot.inductionOn with
    | _ q =>
      exact congrArg (fun p => homotopyOrbitSpace.mk p PUnit.unit)
        ((homeomorphUniversalSpace (G := G)).symm_apply_apply q.1)
  · intro c
    induction c using Quotient.inductionOn' with
    | _ y =>
      exact congrArg (ClassifyingSpace.proj G)
        ((homeomorphUniversalSpace (G := G)).apply_symm_apply y)
  · exact continuous_quot_lift _ ((ClassifyingSpace.proj G).continuous.comp
      ((homeomorphUniversalSpace (G := G)).continuous.comp continuous_fst))
  · exact Continuous.quotient_lift
      (homotopyOrbitSpace_isQuotientMap_mk.continuous.comp
        ((homeomorphUniversalSpace (G := G)).symm.continuous.prodMk continuous_const)) _
  · exact congrArg (fun v : Fin (n + 1) → G => ClassifyingSpace.proj G (UniversalSpace.simplex v s))
      (funext fun j => one_mul (Fin.partialProd gs j))

/-- For a trivial action the Borel construction is the product `BG × X`. -/
theorem homotopyOrbitSpace_nonempty_homeomorph_prod {X : Type u} [TopologicalSpace X]
    [MulAction G X] (hX : ∀ (g : G) (x : X), g • x = x) :
    Nonempty (homotopyOrbitSpace G X ≃ₜ homotopyOrbitSpace G PUnit.{u + 1} × X) := by
  have hπ : IsQuotientMap (Prod.map (Quot.mk (homotopyOrbitSpace.Rel G PUnit.{u + 1}))
      (id : X → X)) :=
    (homotopyOrbitSpace.isOpenMap_quotMk.prodMap IsOpenMap.id).isQuotientMap
      (continuous_quot_mk.prodMap continuous_id)
      (Quot.mk_surjective.prodMap Function.surjective_id)
  refine ⟨{ toFun := Quot.lift (fun q => (homotopyOrbitSpace.mk q.1 PUnit.unit, q.2)) ?_
            invFun := fun c => Quot.lift (fun q => homotopyOrbitSpace.mk q.1 c.2) ?_ c.1
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · rintro a b ⟨g, rfl⟩
    exact Prod.ext (homotopyOrbitSpace_mk_smul g a.1 PUnit.unit).symm (hX g a.2).symm
  · rintro a b ⟨g, rfl⟩
    have := homotopyOrbitSpace_mk_smul g a.1 c.2
    rw [hX] at this
    exact this.symm
  · intro c
    induction c using Quot.inductionOn
    rfl
  · rintro ⟨c, x⟩
    induction c using Quot.inductionOn
    rfl
  · exact continuous_quot_lift _
      ((homotopyOrbitSpace_isQuotientMap_mk.continuous.comp
        (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
  · refine hπ.continuous_iff.2 ?_
    exact homotopyOrbitSpace_isQuotientMap_mk.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

/-- For the action of a locally compact Hausdorff group on itself by left translation, the
Borel construction is the space `EG`: a homeomorphism carries the class of `(p, g)` to
`g⁻¹ • p`, so that every class is the class of exactly one pair `(p, 1)`. -/
theorem homotopyOrbitSpace_self_exists_homeomorph [LocallyCompactSpace G] [T2Space G] :
    ∃ e : homotopyOrbitSpace G G ≃ₜ (EG G).V, ∀ (p : (EG G).V) (g : G),
      e (homotopyOrbitSpace.mk p g) = TopCat.Hom.hom ((EG G).ρ g⁻¹) p := by
  refine ⟨{ toFun := Quot.lift (fun q => TopCat.Hom.hom ((EG G).ρ q.2⁻¹) q.1) ?_
            invFun := fun p => homotopyOrbitSpace.mk p 1
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ _ => rfl⟩
  · rintro a b ⟨g, rfl⟩
    change a.2⁻¹ • (show TwoSidedBar G G PUnit.{u + 1} from a.1) =
      (g * a.2)⁻¹ • g • (show TwoSidedBar G G PUnit.{u + 1} from a.1)
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  · intro c
    induction c using Quot.inductionOn with
    | _ q =>
      refine homotopyOrbitSpace_mk_eq_mk_iff.2 ⟨q.2, ?_, mul_one q.2⟩
      exact smul_inv_smul q.2 (show TwoSidedBar G G PUnit.{u + 1} from q.1)
  · intro p
    change (1 : G)⁻¹ • (show TwoSidedBar G G PUnit.{u + 1} from p) = p
    rw [inv_one, one_smul]
  · exact continuous_quot_lift _
      ((continuous_smul (Γ := G) (H := G) (G := G) (F := PUnit.{u + 1})).comp
        (continuous_snd.inv.prodMk continuous_fst))
  · exact homotopyOrbitSpace_isQuotientMap_mk.continuous.comp
      (continuous_id.prodMk continuous_const)

/-- For the trivial group the Borel construction is `X`. -/
theorem homotopyOrbitSpace_nonempty_homeomorph_of_subsingleton [Subsingleton G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] : Nonempty (homotopyOrbitSpace G X ≃ₜ X) := by
  have : Subsingleton (TwoSidedBar G G PUnit.{u + 1}) := subsingleton_of_subsingleton
  refine ⟨{ toFun := Quot.lift (fun q => q.2) ?_
            invFun := fun x => homotopyOrbitSpace.mk
              (TwoSidedBar.mk ((1 : G), Fin.elim0, PUnit.unit) (stdSimplex.vertex 0)) x
            left_inv := ?_
            right_inv := fun _ => rfl
            continuous_toFun := continuous_quot_lift _ continuous_snd
            continuous_invFun := homotopyOrbitSpace_isQuotientMap_mk.continuous.comp
              (continuous_const.prodMk continuous_id) }⟩
  · rintro a b ⟨g, rfl⟩
    rw [Subsingleton.elim g 1, one_smul]
  · intro c
    induction c using Quot.inductionOn with
    | _ q =>
      exact congrArg (fun p => homotopyOrbitSpace.mk p q.2)
        (Subsingleton.elim (α := TwoSidedBar G G PUnit.{u + 1}) _ _)

/-- For a nontrivial group the Borel construction of a one-point space is not a point: the
homotopy orbit space `BG` is not the orbit space of the point. -/
theorem homotopyOrbitSpace_punit_nontrivial [Nontrivial G] :
    Nontrivial (homotopyOrbitSpace G PUnit.{u + 1}) := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let W : homotopyOrbitSpace G PUnit.{u + 1} → ℝ :=
    Quot.lift (fun q => weightIn {firstVertex (H := G) (G := G) (F := PUnit.{u + 1}) q.1} q.1) <| by
      rintro a b ⟨k, rfl⟩
      change weightIn {firstVertex (H := G) (G := G) (F := PUnit.{u + 1}) a.1} a.1 =
        weightIn {firstVertex (k • (show TwoSidedBar G G PUnit.{u + 1} from a.1))}
          (k • (show TwoSidedBar G G PUnit.{u + 1} from a.1))
      rw [firstVertex_smul, weightIn_smul]
      congr 1
      ext h
      simp
  let s : stdSimplex ℝ (Fin (1 + 1)) := ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩
  have hs : stdSimplex.firstPos s = 0 :=
    le_antisymm (stdSimplex.firstPos_le (by norm_num : (0 : ℝ) < 1 / 2)) (Fin.zero_le _)
  have h₀ : W (homotopyOrbitSpace.mk
      (TwoSidedBar.mk ((1 : G), Fin.elim0, PUnit.unit) (stdSimplex.vertex 0)) PUnit.unit) = 1 := by
    change weightIn {firstVertex _} _ = 1
    rw [firstVertex_mk_zero, weightIn_mk_zero]
    simp
  have h₁ : W (homotopyOrbitSpace.mk
      (TwoSidedBar.mk ((1 : G), fun _ : Fin 1 => g, PUnit.unit) s) PUnit.unit) = 1 / 2 := by
    have hP : Fin.partialProd (fun _ : Fin 1 => g) 1 = g := by
      rw [← Fin.succ_zero_eq_one, Fin.partialProd_succ]
      simp
    have hs' : ∀ i, s i = 1 / 2 := fun _ => rfl
    change weightIn {firstVertex _} _ = 1 / 2
    rw [firstVertex_mk, hs, weightIn_mk, Fin.sum_univ_two]
    simp [vertex, hP, hg, hs']
  refine ⟨⟨homotopyOrbitSpace.mk
      (TwoSidedBar.mk ((1 : G), Fin.elim0, PUnit.unit) (stdSimplex.vertex 0)) PUnit.unit,
    homotopyOrbitSpace.mk
      (TwoSidedBar.mk ((1 : G), fun _ : Fin 1 => g, PUnit.unit) s) PUnit.unit, fun h => ?_⟩⟩
  have := congrArg W h
  rw [h₀, h₁] at this
  norm_num at this

/-- The Borel construction of the circle group acting on itself by translation is
contractible. -/
theorem homotopyOrbitSpace_circle_contractibleSpace :
    ContractibleSpace (homotopyOrbitSpace Circle Circle) := by
  obtain ⟨e, -⟩ := homotopyOrbitSpace_self_exists_homeomorph (G := Circle)
  have : ContractibleSpace (EG Circle).V := contractibleSpace
  exact e.toHomotopyEquiv.contractibleSpace

end Values

end MulAction
