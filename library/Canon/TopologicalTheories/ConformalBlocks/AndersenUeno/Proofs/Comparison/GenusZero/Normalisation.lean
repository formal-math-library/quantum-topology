/-
The comparison of the spheres of boxes made compatible with capping by a disc.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.GenusZero.Induction

/-!
# Normalisation by capping

Capping a point labelled by the unit with a disc multiplies a comparison of the spheres of boxes
by a factor which depends on the number of boxes.  The cluster of the unit shifts this number by
a period, so a scalar for each number makes all these factors equal.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.exists_isBoxy`: spheres of boxes with one further label.
* `FarTopology.ConformalBlocks.SkeinVacua.periodScale`: the scalars;
  `FarTopology.ConformalBlocks.SkeinVacua.periodScale_add`: their recursion.
* `FarTopology.ConformalBlocks.SkeinVacua.exists_normalised`: the normalised comparison.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks.SkeinVacua

variable {Λ : Type}

/-- The number of points of a standard sphere. -/
theorem card_points_standardSphere (n : ℕ) : (standardSphere n).points.card = n :=
  (Fintype.card_coe _).symm.trans
    ((Fintype.card_congr (standardNumbering n).symm).trans (Fintype.card_fin n))

/-- A standard sphere with one further label is a sphere of boxes. -/
theorem exists_isBoxy (β μ : Λ) (n : ℕ) :
    ∃ (X : Labeled Λ) (q : X.toMarkedSurface.points),
      IsBoxy β X q ∧ X.label q = μ ∧ X.toMarkedSurface.points.card = n + 1 := by
  refine ⟨standardLabeled (Fin.cons μ fun _ : Fin n => β), standardNumbering (n + 1) 0,
    ⟨isSphere_markedSphere _ _, fun x hx => ?_⟩, ?_, card_points_standardSphere _⟩
  · obtain ⟨j, rfl⟩ := (standardNumbering (n + 1)).surjective x
    rw [standardLabeled_label]
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h => hx (congrArg _ h)
    exact Fin.cons_succ _ _ _
  · rw [standardLabeled_label]
    rfl

/-- A morphism keeps the number of points. -/
theorem card_points_eq_of_hom {X Y : Labeled Λ} (f : X ⟶ Y) :
    X.toMarkedSurface.points.card = Y.toMarkedSurface.points.card := by
  obtain ⟨φ, -⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  let e : X.toMarkedSurface.points ≃ Y.toMarkedSurface.points :=
    φ.1.toEquiv.subtypeEquiv fun x => (φ.2.apply_mem_points_iff x).symm
  simpa using Fintype.card_congr e

/-- The scalars which turn factors `t n` into `t 0` with period `N`. -/
def periodScale (N : ℕ) (t : ℕ → ℂˣ) (n : ℕ) : ℂˣ :=
  ∏ i ∈ Finset.range (n / N), t (n % N + N * i) / t 0

/-- One period further the scalar is multiplied by the factor. -/
theorem periodScale_add {N : ℕ} (hN : 0 < N) (t : ℕ → ℂˣ) (n : ℕ) :
    periodScale N t (n + N) = periodScale N t n * (t n / t 0) := by
  rw [periodScale, periodScale, Nat.add_div_right n hN, Nat.add_mod_right, Finset.prod_range_succ,
    Nat.mod_add_div]

/-- The scalar of a period is one. -/
theorem periodScale_self {N : ℕ} (hN : 0 < N) (t : ℕ → ℂˣ) : periodScale N t N = 1 := by
  simp [periodScale, Nat.div_self hN]

variable [LabelSet Λ] [Finite Λ] {β : Λ} {V W : BordismB.ModularFunctor Λ}

omit [Finite Λ] in
/-- The disc with the label of the unit is a sphere of boxes. -/
theorem isBoxy_unitDisc (β : Λ) :
    IsBoxy β (standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ)) (standardNumbering 1 0) :=
  ⟨isSphere_markedSphere _ _, fun x hx => absurd (eq_standardNumbering_one x) hx⟩

/-- The space of this disc is not zero. -/
theorem nontrivial_unitDisc (U : BordismB.ModularFunctor Λ) :
    Nontrivial (U.obj (standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ))) :=
  Module.nontrivial_of_finrank_eq_succ (n := 0) (Comparison.finrank_standardLabeled_one U)

variable (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W)

include hV hW in
/-- **The normalised comparison**: every disc capping a sphere of boxes has one factor. -/
theorem exists_normalised (D : BoxData V W β) (hβ : β ≠ LabelSet.one) :
    ∃ (D' : BoxData V W β) (J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X) (e : ℂˣ),
      (∀ r, IsClusterExtension D' r J) ∧ ∀ X q, IsBoxy β X q →
        HasFactor J (standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ)) (standardNumbering 1 0)
          X q e := by
  classical
  obtain ⟨J, hJ⟩ := exists_clusterExtension hV hW D
  have hJs := isSphereFamily_of_clusterExtension hJ
  set C := standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ) with hCdef
  set p : C.toMarkedSurface.points := standardNumbering 1 0
  have hp : C.label p = LabelSet.one := standardLabeled_label _ _
  have hC : IsBoxy β C p := isBoxy_unitDisc β
  have : Nontrivial (V.obj C) := nontrivial_unitDisc V
  choose X q hX hq hc using exists_isBoxy β (LabelSet.one : Λ)
  have hz : ∀ n, ∃ (Z : Labeled Λ) (c : _)
      (G : (C.toMarkedSurface.union (X n).toMarkedSurface).Glueing (sumInl _ _ p)
        (sumInr _ _ (q n)) c Z.toMarkedSurface), IsPairLabelling G ∧ IsSphere Z.toMarkedSurface :=
    fun n =>
      exists_isPairLabelling C (X n) hC.1 (hX n).1 p (q n) (by rw [hp, hq, LabelSet.dual_one])
  choose Z c G h hZ using hz
  let t : ℕ → ℂˣ := fun n => if hn : Nontrivial (V.obj (X n)) then
    (exists_factor hJs D (h n) hC (hX n) (hZ n)).choose else 1
  have ht : ∀ n, IsPairCompatible (h n) (t n) (J C) (J (X n)) (J (Z n)) := fun n => by
    by_cases hn : Nontrivial (V.obj (X n))
    · simp only [t, dif_pos hn]
      exact (exists_factor hJs D (h n) hC (hX n) (hZ n)).choose_spec
    · exact isPairCompatible_of_subsingleton _ _ (hJs.bijective _ hC.1).surjective
        (hJs.bijective _ (hX n).1).surjective _ (Or.inr (not_nontrivial_iff_subsingleton.1 hn))
  set one : Λ := LabelSet.one
  set N := (D.cluster one).toMarkedSurface.points.card - 1
  have hN : 0 < N := by
    have := D.two_le_card
    show 0 < (D.cluster LabelSet.one).toMarkedSurface.points.card - 1
    omega
  set σ := periodScale N t
  let D' : BoxData V W β :=
    { D with
      base := fun Y => (σ Y.toMarkedSurface.points.card : ℂ) • D.base Y
      base_bijective := fun Y hY =>
        (LinearEquiv.smulOfUnit (σ Y.toMarkedSurface.points.card)).bijective.comp
          (D.base_bijective Y hY)
      base_natural := fun Y Y' f hY hY' x => by
        simp only [LinearMap.smul_apply, D.base_natural Y Y' f hY hY', map_smul,
          card_points_eq_of_hom f] }
  obtain ⟨J', hJ'⟩ := exists_clusterExtension hV hW D'
  have hJ's := isSphereFamily_of_clusterExtension hJ'
  -- the cluster of the unit shifts the number of boxes by the period
  have key : ∀ (Y : Labeled Λ) (y : Y.toMarkedSurface.points) (m : ℕ), IsBoxy β Y y →
      Y.label y = one → Y.toMarkedSurface.points.card = m + 1 →
      J' Y = (σ (m + N) : ℂ) • J Y := fun Y y m hY hy hm => by
    obtain ⟨Q, d, H, k, hQ⟩ :=
      exists_isPairLabelling (D.cluster one) Y (D.isBoxy _).1 hY.1 (D.point one) y
      (by rw [D.label_point, hy, LabelSet.dual_one])
    have hall : IsAllBox β Q := k.isAllBox hQ (D.isBoxy one).2 hY.2
    have hcard : Q.toMarkedSurface.points.card = m + N := by
      have := card_points_of_pair k
      omega
    have := D.nontrivial one
    refine eq_of_map_eq_map (D.bijective one).injective (LinearMap.ext fun w => ?_)
    obtain ⟨z, rfl⟩ := surjective_pairComponent (V := V) k w
    have e₁ := (hJ _).cluster one Y Q y d H k hY.1 hQ (hy.trans_ne hβ.symm) le_rfl z
    have e₂ := (hJ' _).cluster one Y Q y d H k hY.1 hQ (hy.trans_ne hβ.symm) le_rfl z
    rw [(hJ 0).base Q hall, one_smul] at e₁
    rw [(hJ' 0).base Q hall, one_smul] at e₂
    rw [TensorProduct.map_smul_right, LinearMap.smul_apply, ← e₁, ← e₂, ← map_smul, ← hcard]
    rfl
  have hC0 : J' C = J C := by
    rw [key C p 0 hC hp (card_points_standardSphere 1), Nat.zero_add,
      show σ N = 1 from periodScale_self hN t, Units.val_one, one_smul]
  refine ⟨D', J', t 0, hJ', fun Y y hY Q d H k hQ => ?_⟩
  have hy : Y.label y = one := (k.label_right).trans (by rw [hp, LabelSet.dual_one])
  have hpos := Finset.card_pos.2 ⟨_, y.2⟩
  set n := Y.toMarkedSurface.points.card - 1
  obtain ⟨f, hf⟩ := exists_hom_of_isBoxy (hX n) hY (hy.trans (hq n).symm) (by rw [hc]; omega)
  suffices hn : IsPairCompatible (h n) (t 0) (J' C) (J' (X n)) (J' (Z n)) from
    isPairCompatible_of_hom hJ's hn k hC.1 hC.1 (hX n).1 hY.1 (hZ n) hQ (𝟙 C) f
      (mapsPoint_id _ _) hf
  intro z
  have hall : IsAllBox β (Z n) := (h n).isAllBox (hZ n) hC.2 (hX n).2
  have hcard : (Z n).toMarkedSurface.points.card = n := by
    have := card_points_of_pair (h n)
    have := hc n
    have : C.toMarkedSurface.points.card = 1 := card_points_standardSphere 1
    omega
  rw [hC0, key (X n) (q n) n (hX n) (hq n) (hc n), (hJ' 0).base _ hall,
    TensorProduct.map_smul_right, LinearMap.smul_apply]
  show pairComponent W (h n) ((σ (Z n).toMarkedSurface.points.card : ℂ) • D.base (Z n) z) = _
  rw [map_smul, ← (hJ 0).base _ hall, ht n z, hcard, show σ (n + N) = σ n * (t n / t 0) from
    periodScale_add hN t n, LinearMap.smul_apply, smul_smul, smul_smul, ← Units.val_mul,
    ← Units.val_mul,
    mul_left_comm (t 0) (σ n), mul_div_cancel]

end FarTopology.ConformalBlocks.SkeinVacua
