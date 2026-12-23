/-
The triples of the twists that fix the first curve of the configuration, and of the turn of it.
-/
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.Cut

/-!
# The generators of the stabiliser of the first curve

The first curve is the rim of the first hole.  The twists along the circles that miss it and the
turn of it respect the cut surface; the sides of the rim keep their places under the twists and
change places under the turn.  On the closed surface of genus less one the twist along the first
rim and the turn do nothing, and the twists along the circles round the first two holes on either
sheet are that along the rim of the first hole left.

## Main definitions

* `Surface.Wajnryb.side`: the two sides of the rim.
* `Surface.Wajnryb.sided`: the compatible triples that permute the sides.

## Main results

* `Surface.Wajnryb.rimTriple_mem`, `Surface.Wajnryb.exists_upperTriple`,
  `Surface.Wajnryb.exists_lowerTriple`, `Surface.Wajnryb.exists_turnTriple`
-/

open Canon.CharacterVariety.HandlebodyDensity
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open Function

namespace Surface.Wajnryb

variable {h : ℕ}

/-- An endomorphism with a left inverse that it also undoes is an automorphism. -/
theorem exists_mulAut {K : Type*} [Group K] (a b : K →* K) (h1 : ∀ v, a (b v) = v)
    (h2 : ∀ v, b (a v) = v) : ∃ f : MulAut K, ∀ v, f v = a v :=
  ⟨MonoidHom.toMulEquiv a b (MonoidHom.ext h2) (MonoidHom.ext h1), fun _ => rfl⟩

/-- An automorphism of the surface that restricts to the cut surface as given homomorphisms gives
a compatible triple. -/
theorem exists_compatible (ψ : MulAut (SurfaceGroup (h + 1))) (α β : CutGroup h →* CutGroup h)
    (α' : MulAut (SurfaceGroup h))
    (hα : ψ.toMonoidHom.comp (cutHom h) = (cutHom h).comp α)
    (hβ : (ψ⁻¹).toMonoidHom.comp (cutHom h) = (cutHom h).comp β)
    (hα' : α'.toMonoidHom.comp (collapseHom h) = (collapseHom h).comp α) :
    ∃ t ∈ compatible h, t.1 = ψ ∧ (∀ v, t.2.1 v = α v) ∧ t.2.2 = α' := by
  have eα : ∀ v, ψ (cutHom h v) = cutHom h (α v) := DFunLike.congr_fun hα
  have eβ : ∀ v, ψ⁻¹ (cutHom h v) = cutHom h (β v) := DFunLike.congr_fun hβ
  obtain ⟨a, ha⟩ := exists_mulAut α β
    (fun v => cutHom_injective (by rw [← eα, ← eβ, MulAut.apply_inv_self]))
    fun v => cutHom_injective (by rw [← eβ, ← eα, MulAut.inv_apply_self])
  exact ⟨(ψ, a, α'), ⟨fun v => by rw [eα, ha],
    fun v => by rw [ha]; exact DFunLike.congr_fun hα' v⟩, rfl, ha, rfl⟩

/-- Homomorphisms of the cut surface are decided on the rim and the tuple of the other holes. -/
theorem cutGroup_ext {K : Type*} [Group K] {f f' : CutGroup h →* K}
    (h0 : f (rimLoop h) = f' (rimLoop h))
    (h1 : ∀ k < h, f (cutTail h ((puncturedTuple h).x k)) = f' (cutTail h ((puncturedTuple h).x k)))
    (h2 : ∀ k < h, f (cutTail h ((puncturedTuple h).s k)) = f' (cutTail h ((puncturedTuple h).s k))) :
    f = f' :=
  FreeGroup.ext_hom _ _ fun o => by
    rcases o with _ | ⟨⟨k, hk⟩, b⟩
    · exact h0
    · cases b
      · simpa [puncturedTuple, hk, cutTail] using h1 k hk
      · simpa [puncturedTuple, hk, cutTail] using h2 k hk

/-- The homomorphism of the cut surface with given values. -/
def cutLift {K : Type*} [Group K] (h : ℕ) (a : K) (P : Tuple K) : CutGroup h →* K :=
  FreeGroup.lift fun o => o.elim a fun b => puncturedHom h P (FreeGroup.of b)

/-- Its values on the rim and the other loops. -/
theorem cutLift_apply {K : Type*} [Group K] (a : K) {P : Tuple K} :
    cutLift h a P (rimLoop h) = a ∧ ∀ k < h,
      cutLift h a P (cutTail h ((puncturedTuple h).x k)) = P.x k ∧
        cutLift h a P (cutTail h ((puncturedTuple h).s k)) = P.s k :=
  ⟨by simp [cutLift, rimLoop], fun k hk => by
    simp [cutLift, cutTail, puncturedTuple, puncturedHom, hk]⟩

/-- The values of the inclusion of the cut surface. -/
theorem cutHom_cutTail_tuple {k : ℕ} (hk : k < h) :
    cutHom h (cutTail h ((puncturedTuple h).x k)) = (universalTuple (h + 1)).x (k + 1) ∧
      cutHom h (cutTail h ((puncturedTuple h).s k)) = (universalTuple (h + 1)).s (k + 1) := by
  simp [puncturedTuple, puncturedHom, hk, Tuple.tail]

/-- The values of filling and closing. -/
theorem closeHom_tuple {k : ℕ} (hk : k < h) :
    closeHom h ((puncturedTuple h).x k) = (universalTuple h).x k ∧
      closeHom h ((puncturedTuple h).s k) = (universalTuple h).s k := by
  simp [closeHom, puncturedTuple, puncturedHom, hk]

/-- The values of a homomorphism with given values on the free tuple. -/
theorem puncturedHom_tuple {K : Type*} [Group K] (P : Tuple K) {k : ℕ} (hk : k < h) :
    puncturedHom h P ((puncturedTuple h).x k) = P.x k ∧
      puncturedHom h P ((puncturedTuple h).s k) = P.s k := by
  simp [puncturedTuple, puncturedHom, hk]

/-- Closing kills the relator, the filled partner. -/
theorem closeHom_fillHom_partnerLoop : closeHom h (fillHom h (partnerLoop h)) = 1 := by
  have hU := map_puncturedTuple (isSupported_universalTuple h)
  rw [partnerLoop, map_mul, fillHom_rimLoop, one_mul, fillHom_cutTail, map_mul, map_inv,
    map_prefixProd, map_prefixProd, ← Tuple.y_map, mul_inv_eq_one]
  show prefixProd ((puncturedTuple h).map (closeHom h)).x h = _
  rw [closeHom, hU]
  exact relation_universalTuple.symm

variable (h) in
/-- The two sides of the rim, each run round with the surface on its left. -/
noncomputable def side : Bool → SurfaceGroup (h + 1)
  | true => (universalTuple (h + 1)).x 0
  | false => ((universalTuple (h + 1)).y 0)⁻¹

variable (h) in
/-- The compatible triples that carry the sides of the rim to conjugates of sides. -/
noncomputable def sided : Subgroup (CutTriple h) where
  carrier := {t | t ∈ compatible h ∧ ∃ σ : Equiv.Perm Bool, ∀ d, ∃ e : CutGroup h,
    t.1 (side h d) = cutHom h e * side h (σ d) * (cutHom h e)⁻¹}
  one_mem' := ⟨one_mem _, 1, fun d => ⟨1, by simp⟩⟩
  mul_mem' := by
    rintro t t' ⟨ht, σ, hσ⟩ ⟨ht', τ, hτ⟩
    refine ⟨mul_mem ht ht', σ * τ, fun d => ?_⟩
    obtain ⟨e', he'⟩ := hτ d
    obtain ⟨e, he⟩ := hσ (τ d)
    exact ⟨t.2.1 e' * e, by simp [MulAut.mul_apply, he', ht.1, he, mul_assoc]⟩
  inv_mem' := by
    rintro t ⟨ht, σ, hσ⟩
    refine ⟨inv_mem ht, σ⁻¹, fun d => ?_⟩
    obtain ⟨e, he⟩ := hσ (σ⁻¹ d)
    refine ⟨((t.2.1)⁻¹ e)⁻¹, ?_⟩
    rw [Prod.fst_inv, MulAut.inv_def, MulEquiv.symm_apply_eq]
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at he
    simp [ht.1, he, mul_assoc]

/-- Conjugations are sided. -/
theorem conjTriple_mem_sided (v : CutGroup h) : conjTriple v ∈ sided h :=
  ⟨conjTriple_mem v, 1, fun _ => ⟨v, by simp [conjTriple]⟩⟩

/-- A triple fixing both sides is sided. -/
theorem mem_sided_of_fixed {t : CutTriple h} (ht : t ∈ compatible h)
    (hx : t.1 ((universalTuple (h + 1)).x 0) = (universalTuple (h + 1)).x 0)
    (hy : t.1 ((universalTuple (h + 1)).y 0) = (universalTuple (h + 1)).y 0) : t ∈ sided h :=
  ⟨ht, 1, fun d => ⟨1, by cases d <;> simp [side, hx, hy]⟩⟩

/-- The values of a twist on the loops. -/
theorem surfaceAut_apply {g : ℕ} {σ : Circle} (hσ : σ.Valid g) (n : ℤ) (k : ℕ) :
    Circle.surfaceAut hσ n ((universalTuple g).x k) =
        (σ.act g (σ.center (universalTuple g) ^ n) (universalTuple g)).x k ∧
      Circle.surfaceAut hσ n ((universalTuple g).s k) =
        (σ.act g (σ.center (universalTuple g) ^ n) (universalTuple g)).s k :=
  ⟨congrFun (congrArg Tuple.x (Circle.map_surfaceAut hσ n)) k,
    congrFun (congrArg Tuple.s (Circle.map_surfaceAut hσ n)) k⟩

/-- Opposite powers of a twist are inverse automorphisms. -/
theorem surfaceAut_inv {g : ℕ} {σ : Circle} (hσ : σ.Valid g) (n : ℤ) :
    (Circle.surfaceAut hσ n)⁻¹ = Circle.surfaceAut hσ (-n) :=
  MulEquiv.ext fun v => by
    rw [MulAut.inv_def, MulEquiv.symm_apply_eq]
    exact (DFunLike.congr_fun (Circle.surfaceEnd_comp_neg hσ n) v).symm

variable (h) in
/-- The triple of the twist along the rim. -/
noncomputable def rimTriple : CutTriple h :=
  (Circle.surfaceAut (σ := .rim 0) (g := h + 1) (Nat.succ_pos h) 1, 1, 1)

/-- It is sided. -/
theorem rimTriple_mem : rimTriple h ∈ sided h := by
  have hv := fun k => surfaceAut_apply (σ := .rim 0) (g := h + 1) (Nat.succ_pos h) 1 k
  refine mem_sided_of_fixed ⟨fun v => ?_, fun v => rfl⟩ (hv 0).1 ?_
  · refine DFunLike.congr_fun (cutGroup_ext
      (f := (rimTriple h).1.toMonoidHom.comp (cutHom h)) (f' := cutHom h) ?_
      (fun k hk => ?_) fun k hk => ?_) v <;>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rimTriple]
    · rw [cutHom_rimLoop, (hv 0).1]; rfl
    · rw [(cutHom_cutTail_tuple hk).1, (hv _).1]; rfl
    · rw [(cutHom_cutTail_tuple hk).2, (hv _).2]; simp [Circle.act]
  · simp only [rimTriple, Tuple.y, map_mul, map_inv, (hv 0).1, (hv 0).2]
    simp [Circle.act, Circle.center]

/-- The value of the twist of the upper sheet round the first two holes on the cut surface. -/
def upperCut (h : ℕ) (n : ℤ) : CutGroup h →* CutGroup h :=
  let P := (puncturedTuple h).map (cutTail h)
  let m := (rimLoop h * P.x 0) ^ n
  cutLift h (m⁻¹ * rimLoop h * m)
    ⟨fun k => if k = 0 then m⁻¹ * P.x k * m else P.x k,
      fun k => if k = 0 then P.s k * m else P.s k⟩

/-- The twist along the circle of the upper sheet round the first two holes: one side is
conjugated and the other fixed; filled, it is the twist along the rim of the first hole left. -/
theorem exists_upperTriple (hh : 1 ≤ h) (n : ℤ) :
    ∃ t ∈ sided h, t.1 = Circle.surfaceAut (σ := .upper 0 2) (g := h + 1)
        ⟨Nat.zero_le _, by omega⟩ n ∧
      t.2.1 (rimLoop h) = ((rimLoop h * cutTail h ((puncturedTuple h).x 0)) ^ n)⁻¹ * rimLoop h *
        (rimLoop h * cutTail h ((puncturedTuple h).x 0)) ^ n ∧
      t.2.1 (partnerLoop h) = partnerLoop h ∧
      (∀ v, fillHom h (t.2.1 v) = Circle.puncturedEnd h (.rim 0) n (fillHom h v)) ∧
      t.2.2 = Circle.surfaceAut (σ := .rim 0) (g := h) hh n := by
  set U := universalTuple (h + 1)
  have hv : (Circle.upper 0 2).Valid (h + 1) := ⟨Nat.zero_le _, by omega⟩
  have hm : ∀ n : ℤ, cutHom h ((rimLoop h * cutTail h ((puncturedTuple h).x 0)) ^ n) =
      (Circle.upper 0 2).center U ^ n := fun n => by
    rw [map_zpow, map_mul, cutHom_rimLoop, (cutHom_cutTail_tuple hh).1]
    simp [Circle.center, prefixProd_succ, U]
  have hmf : ∀ n : ℤ, fillHom h ((rimLoop h * cutTail h ((puncturedTuple h).x 0)) ^ n) =
      (puncturedTuple h).x 0 ^ n := fun n => by simp
  have hψ : ∀ n : ℤ, (Circle.surfaceAut hv n).toMonoidHom.comp (cutHom h) =
      (cutHom h).comp (upperCut h n) := fun n => by
    refine cutGroup_ext ?_ (fun k hk => ?_) fun k hk => ?_ <;>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, upperCut]
    · rw [(cutLift_apply _).1, cutHom_rimLoop, (surfaceAut_apply hv n 0).1]
      simp only [Tuple.map, Function.comp_apply, map_mul, map_inv, hm, cutHom_rimLoop]
      simp [Circle.act, U]
    · rw [((cutLift_apply _).2 k hk).1, (cutHom_cutTail_tuple hk).1, (surfaceAut_apply hv n _).1]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [if_pos, Tuple.map, Function.comp_apply, map_mul, map_inv, hm,
          (cutHom_cutTail_tuple hk).1]
        simp [Circle.act, U]
      · simp only [if_neg hk0, Tuple.map, Function.comp_apply, (cutHom_cutTail_tuple hk).1]
        simp [Circle.act, hk0]
    · rw [((cutLift_apply _).2 k hk).2, (cutHom_cutTail_tuple hk).2, (surfaceAut_apply hv n _).2]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [if_pos, Tuple.map, Function.comp_apply, map_mul, hm,
          (cutHom_cutTail_tuple hk).2]
        simp [Circle.act, U]
      · simp only [if_neg hk0, Tuple.map, Function.comp_apply, (cutHom_cutTail_tuple hk).2]
        simp [Circle.act, hk0]
  have hfill : ∀ n : ℤ, (Circle.puncturedEnd h (.rim 0) n).comp (fillHom h) =
      (fillHom h).comp (upperCut h n) := fun n => by
    refine cutGroup_ext ?_ (fun k hk => ?_) fun k hk => ?_ <;>
      simp only [MonoidHom.comp_apply, upperCut, Circle.puncturedEnd]
    · rw [(cutLift_apply _).1, fillHom_rimLoop, map_one]
      simp only [Tuple.map, Function.comp_apply, map_mul, map_inv, hmf, fillHom_rimLoop]
      simp
    · rw [((cutLift_apply _).2 k hk).1, fillHom_cutTail, (puncturedHom_tuple _ hk).1]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [if_pos, Tuple.map, Function.comp_apply, map_mul, map_inv, hmf, fillHom_cutTail]
        simp only [Circle.act]
        group
      · simp [Circle.act, hk0, Tuple.map]
    · rw [((cutLift_apply _).2 k hk).2, fillHom_cutTail, (puncturedHom_tuple _ hk).2]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [if_pos, Tuple.map, Function.comp_apply, map_mul, hmf, fillHom_cutTail]
        simp [Circle.act, Circle.center]
      · simp [Circle.act, hk0, Tuple.map]
  have hclose : (Circle.surfaceAut (σ := .rim 0) (g := h) hh n).toMonoidHom.comp (closeHom h) =
      (closeHom h).comp (Circle.puncturedEnd h (.rim 0) n) := puncturedHom_ext <| by
    show ((puncturedTuple h).map (closeHom h)).map _ =
      ((puncturedTuple h).map (Circle.puncturedEnd h (.rim 0) n)).map (closeHom h)
    rw [Circle.map_puncturedEnd (σ := .rim 0) hh, ← Circle.act_map, map_zpow, ← Circle.center_map,
      closeHom, map_puncturedTuple (isSupported_universalTuple h)]
    exact Circle.map_surfaceAut (σ := .rim 0) hh n
  obtain ⟨t, ht, h1, h2, h3⟩ := exists_compatible (Circle.surfaceAut hv n) (upperCut h n)
    (upperCut h (-n)) _ (hψ n) (by rw [surfaceAut_inv]; exact hψ (-n))
    (MonoidHom.ext fun v => (DFunLike.congr_fun hclose (fillHom h v)).trans
      (congrArg (closeHom h) (DFunLike.congr_fun (hfill n) v)))
  have hy : t.1 ((universalTuple (h + 1)).y 0) = (universalTuple (h + 1)).y 0 := by
    simp only [Tuple.y, h1, map_mul, map_inv, (surfaceAut_apply hv n 0).1,
      (surfaceAut_apply hv n 0).2]
    simp [Circle.act]
    group
  refine ⟨t, ⟨ht, 1, fun d => ?_⟩, h1, ?_, cutHom_injective ?_,
    fun v => by rw [h2]; exact (DFunLike.congr_fun (hfill n) v).symm, h3⟩
  · cases d
    · exact ⟨1, by simp [side, hy]⟩
    · refine ⟨((rimLoop h * cutTail h ((puncturedTuple h).x 0)) ^ n)⁻¹, ?_⟩
      rw [map_inv, hm]
      simp only [side, h1, (surfaceAut_apply hv n 0).1]
      simp [Circle.act, U]
  · rw [h2]
    exact (cutLift_apply _).1
  · rw [← ht.1, cutHom_partnerLoop, hy]

/-- The value of the twist of the lower sheet round the first two holes on the cut surface. -/
def lowerCut (h : ℕ) (n : ℤ) : CutGroup h →* CutGroup h :=
  let P := (puncturedTuple h).map (cutTail h)
  cutLift h (rimLoop h) ⟨P.x,
    fun k => if k = 0 then (partnerLoop h * cutTail h ((puncturedTuple h).y 0)) ^ n * P.s k
      else P.s k⟩

/-- The twist along the circle of the lower sheet round the first two holes fixes the rim and on
the closed surface is the twist along the rim of the first hole left. -/
theorem exists_lowerTriple (hh : 1 ≤ h) (n : ℤ) :
    ∃ t ∈ sided h, t.1 = Circle.surfaceAut (σ := .lower 2) (g := h + 1)
        (show 2 ≤ h + 1 by omega) n ∧
      t.2.2 = Circle.surfaceAut (σ := .rim 0) (g := h) hh n := by
  set U := universalTuple (h + 1)
  have hv : (Circle.lower 2).Valid (h + 1) := show 2 ≤ h + 1 by omega
  have hm : ∀ n : ℤ, cutHom h ((partnerLoop h * cutTail h ((puncturedTuple h).y 0)) ^ n) =
      (Circle.lower 2).center U ^ n := fun n => by
    simp only [map_zpow, map_mul, map_inv, cutHom_partnerLoop, Tuple.y,
      (cutHom_cutTail_tuple hh).1, (cutHom_cutTail_tuple hh).2]
    simp [Circle.center, prefixProd_succ, Tuple.y, U]
  have hψ : ∀ n : ℤ, (Circle.surfaceAut hv n).toMonoidHom.comp (cutHom h) =
      (cutHom h).comp (lowerCut h n) := fun n => by
    refine cutGroup_ext ?_ (fun k hk => ?_) fun k hk => ?_ <;>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, lowerCut]
    · rw [(cutLift_apply _).1, cutHom_rimLoop, (surfaceAut_apply hv n 0).1]
      simp [Circle.act]
    · rw [((cutLift_apply _).2 k hk).1, (cutHom_cutTail_tuple hk).1, (surfaceAut_apply hv n _).1]
      simp [Circle.act, Tuple.map, (cutHom_cutTail_tuple hk).1, -cutHom_cutTail]
    · rw [((cutLift_apply _).2 k hk).2, (cutHom_cutTail_tuple hk).2, (surfaceAut_apply hv n _).2]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [if_pos, Tuple.map, Function.comp_apply, map_mul, hm,
          (cutHom_cutTail_tuple hk).2]
        simp [Circle.act, U]
      · simp only [if_neg hk0, Tuple.map, Function.comp_apply, (cutHom_cutTail_tuple hk).2]
        simp [Circle.act, hk0]
  have hr : (Circle.rim 0).Valid h := hh
  have hclose : (Circle.surfaceAut hr n).toMonoidHom.comp (collapseHom h) =
      (collapseHom h).comp (lowerCut h n) := by
    refine cutGroup_ext ?_ (fun k hk => ?_) fun k hk => ?_ <;>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, lowerCut]
    · rw [(cutLift_apply _).1, collapseHom_rimLoop, map_one]
    · rw [((cutLift_apply _).2 k hk).1, collapseHom_cutTail, (closeHom_tuple hk).1,
        (surfaceAut_apply hr n k).1]
      simp [Circle.act, Tuple.map, (closeHom_tuple hk).1]
    · rw [((cutLift_apply _).2 k hk).2, collapseHom_cutTail, (closeHom_tuple hk).2,
        (surfaceAut_apply hr n k).2]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [if_pos, Tuple.map, Function.comp_apply, map_mul, map_zpow, collapseHom_cutTail,
          Tuple.y, map_inv, (closeHom_tuple hk).1, (closeHom_tuple hk).2]
        rw [show collapseHom h (partnerLoop h) = 1 from closeHom_fillHom_partnerLoop, one_mul,
          conj_zpow]
        simp [Circle.act, Circle.center]
      · simp [Circle.act, hk0, Tuple.map, (closeHom_tuple hk).2]
  obtain ⟨t, ht, h1, -, h3⟩ := exists_compatible (Circle.surfaceAut hv n) (lowerCut h n)
    (lowerCut h (-n)) _ (hψ n) (by rw [surfaceAut_inv]; exact hψ (-n)) hclose
  refine ⟨t, ⟨ht, 1, fun d => ?_⟩, h1, h3⟩
  cases d
  · refine ⟨(partnerLoop h * cutTail h ((puncturedTuple h).y 0)) ^ n, ?_⟩
    rw [hm]
    simp only [side, Tuple.y, h1, map_mul, map_inv, (surfaceAut_apply hv n 0).1,
      (surfaceAut_apply hv n 0).2]
    simp [Circle.act, U]
    group
  · refine ⟨1, ?_⟩
    simp only [side, h1, (surfaceAut_apply hv n 0).1]
    simp [Circle.act]

/-- The value of the turn on the cut surface. -/
def turnCut (h : ℕ) : CutGroup h →* CutGroup h :=
  let P := (puncturedTuple h).map (cutTail h)
  cutLift h ((P.s 0)⁻¹ * (partnerLoop h)⁻¹ * P.s 0)
    ⟨fun k => if k = 0 then (P.s 0)⁻¹ * partnerLoop h * P.s 0 * rimLoop h * P.x k else P.x k, P.s⟩

/-- The value of its inverse on the cut surface. -/
def turnCutInv (h : ℕ) : CutGroup h →* CutGroup h :=
  let P := (puncturedTuple h).map (cutTail h)
  cutLift h (rimLoop h * (P.s 0)⁻¹ * (partnerLoop h)⁻¹ * P.s 0 * (rimLoop h)⁻¹)
    ⟨fun k => if k = 0 then rimLoop h * (P.s 0)⁻¹ * partnerLoop h * P.s 0 * P.x k else P.x k, P.s⟩

/-- The turn of the first curve changes the sides of the rim and does nothing on the closed
surface. -/
theorem exists_turnTriple (hh : 1 ≤ h) :
    ∃ t ∈ sided h,
      t.1 = Circle.surfaceAut (σ := .gap 0) (g := h + 1) (Nat.succ_pos h) 1 *
          Circle.surfaceAut (σ := .rim 0) (g := h + 1) (Nat.succ_pos h) 1 *
          Circle.surfaceAut (σ := .rim 0) (g := h + 1) (Nat.succ_pos h) 1 *
          Circle.surfaceAut (σ := .gap 0) (g := h + 1) (Nat.succ_pos h) 1 ∧ t.2.2 = 1 ∧
      t.2.1 (rimLoop h) = (cutTail h ((puncturedTuple h).s 0))⁻¹ * (partnerLoop h)⁻¹ *
          cutTail h ((puncturedTuple h).s 0) ∧
      t.2.1 (partnerLoop h) = partnerLoop h * cutTail h ((puncturedTuple h).s 0) *
          (rimLoop h)⁻¹ * (partnerLoop h * cutTail h ((puncturedTuple h).s 0))⁻¹ ∧
      (∀ v, fillHom h (t.2.1 (t.2.1 v)) = fillHom h v) ∧
      t.2.1 (t.2.1 (rimLoop h)) = (cutTail h ((puncturedTuple h).s 0))⁻¹ * partnerLoop h *
          cutTail h ((puncturedTuple h).s 0) * rimLoop h * ((cutTail h ((puncturedTuple h).s 0))⁻¹ *
          partnerLoop h * cutTail h ((puncturedTuple h).s 0))⁻¹ := by
  set U := universalTuple (h + 1)
  have hvg : (Circle.gap 0).Valid (h + 1) := Nat.succ_pos h
  have hvr : (Circle.rim 0).Valid (h + 1) := Nat.succ_pos h
  set A := Circle.surfaceAut hvg 1
  set B := Circle.surfaceAut hvr 1
  set ψ := A * B * B * A
  have hA0 : A (U.x 0) = U.x 0 * ((U.s 0)⁻¹ * U.s 1) ∧
      A (U.x 1) = ((U.s 0)⁻¹ * U.s 1)⁻¹ * U.x 1 ∧ ∀ k, A (U.s k) = U.s k := by
    refine ⟨?_, ?_, fun k => ?_⟩
    · rw [(surfaceAut_apply hvg 1 0).1]; simp [Circle.act, Circle.center, U]
    · rw [(surfaceAut_apply hvg 1 1).1]
      simp [Circle.act, Circle.center, show h ≠ 0 by omega, U]
    · rw [(surfaceAut_apply hvg 1 k).2]; rfl
  have hA : ∀ k, 2 ≤ k → A (U.x k) = U.x k := fun k hk => by
    rw [(surfaceAut_apply hvg 1 k).1]
    simp [Circle.act, show k ≠ 0 by omega, show k ≠ 1 by omega, U]
  have hB : (∀ k, B (U.x k) = U.x k) ∧ B (U.s 0) = U.s 0 * U.x 0 ∧
      ∀ k, k ≠ 0 → B (U.s k) = U.s k := by
    refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
    · rw [(surfaceAut_apply hvr 1 k).1]; rfl
    · rw [(surfaceAut_apply hvr 1 0).2]; simp [Circle.act, Circle.center, U]
    · rw [(surfaceAut_apply hvr 1 k).2]; simp [Circle.act, hk, U]
  obtain ⟨a0, a1, as⟩ := hA0
  obtain ⟨bx, b0, bs⟩ := hB
  have bs1 : B (U.s 1) = U.s 1 := bs 1 one_ne_zero
  have h0 : ψ (U.x 0) = (U.s 1)⁻¹ * (U.y 0)⁻¹ * U.s 1 := by
    simp only [ψ, MulAut.mul_apply, a0, as, bx, b0, bs1, map_mul, map_inv, Tuple.y]
    group
  have h1 : ψ (U.x 1) = (U.s 1)⁻¹ * U.y 0 * U.s 1 * U.x 0 * U.x 1 := by
    simp only [ψ, MulAut.mul_apply, a0, a1, as, bx, b0, bs1, map_mul, map_inv, Tuple.y]
    group
  have hx : ∀ k, 2 ≤ k → ψ (U.x k) = U.x k := fun k hk => by
    simp [ψ, MulAut.mul_apply, hA k hk, bx]
  have hs : ∀ k, k ≠ 0 → ψ (U.s k) = U.s k := fun k hk => by
    simp [ψ, MulAut.mul_apply, as, bs k hk]
  have hy : ψ (U.y 0) = U.y 0 * U.s 1 * (U.x 0)⁻¹ * (U.s 1)⁻¹ * (U.y 0)⁻¹ := by
    simp only [ψ, MulAut.mul_apply, a0, as, bx, b0, bs1, map_mul, map_inv, Tuple.y]
    group
  obtain ⟨p1, p2⟩ := cutHom_cutTail_tuple (h := h) hh
  simp only [U] at h0 h1 hx hs hy
  have hψ : ψ.toMonoidHom.comp (cutHom h) = (cutHom h).comp (turnCut h) := by
    refine cutGroup_ext ?_ (fun k hk => ?_) fun k hk => ?_ <;>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, turnCut]
    · rw [(cutLift_apply _).1, cutHom_rimLoop, h0]
      simp only [Tuple.map, Function.comp_apply, map_mul, map_inv, p2, cutHom_partnerLoop]
    · rw [((cutLift_apply _).2 k hk).1, (cutHom_cutTail_tuple hk).1]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [if_pos, Tuple.map, Function.comp_apply, map_mul, map_inv, p1, p2,
          cutHom_partnerLoop, cutHom_rimLoop]
        exact h1
      · simp only [if_neg hk0, Tuple.map, Function.comp_apply, (cutHom_cutTail_tuple hk).1]
        exact hx _ (by omega)
    · rw [((cutLift_apply _).2 k hk).2, (cutHom_cutTail_tuple hk).2]
      simp only [Tuple.map, Function.comp_apply, (cutHom_cutTail_tuple hk).2]
      exact hs _ (Nat.succ_ne_zero k)
  have hψi : (ψ⁻¹).toMonoidHom.comp (cutHom h) = (cutHom h).comp (turnCutInv h) := by
    have key : (cutHom h) = ψ.toMonoidHom.comp ((cutHom h).comp (turnCutInv h)) := by
      refine cutGroup_ext ?_ (fun k hk => ?_) fun k hk => ?_ <;>
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, turnCutInv]
      · rw [(cutLift_apply _).1, cutHom_rimLoop]
        simp only [Tuple.map, Function.comp_apply, map_mul, map_inv, p2, cutHom_partnerLoop,
          cutHom_rimLoop, h0, hy, hs 1 one_ne_zero, zero_add]
        group
      · rw [((cutLift_apply _).2 k hk).1, (cutHom_cutTail_tuple hk).1]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [if_pos, Tuple.map, Function.comp_apply, map_mul, map_inv, p1, p2,
            cutHom_partnerLoop, cutHom_rimLoop, zero_add, h0, h1, hy, hs 1 one_ne_zero]
          group
        · simp only [if_neg hk0, Tuple.map, Function.comp_apply, (cutHom_cutTail_tuple hk).1]
          exact (hx _ (by omega)).symm
      · rw [((cutLift_apply _).2 k hk).2, (cutHom_cutTail_tuple hk).2]
        simp only [Tuple.map, Function.comp_apply, (cutHom_cutTail_tuple hk).2]
        exact (hs _ (Nat.succ_ne_zero k)).symm
    refine MonoidHom.ext fun v => ?_
    show ψ⁻¹ (cutHom h v) = _
    rw [show cutHom h v = ψ (cutHom h (turnCutInv h v)) from DFunLike.congr_fun key v,
      MulAut.inv_apply_self]
    rfl
  have hclose : (1 : MulAut (SurfaceGroup h)).toMonoidHom.comp (collapseHom h) =
      (collapseHom h).comp (turnCut h) := by
    have hP : collapseHom h (partnerLoop h) = 1 := closeHom_fillHom_partnerLoop
    refine cutGroup_ext ?_ (fun k hk => ?_) fun k hk => ?_ <;>
      simp only [MonoidHom.comp_apply, turnCut]
    · rw [(cutLift_apply _).1]; simp [Tuple.map, hP]
    · rw [((cutLift_apply _).2 k hk).1]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [Tuple.map, hP]
      · simp [Tuple.map, hk0]
    · rw [((cutLift_apply _).2 k hk).2]; simp [Tuple.map]
  obtain ⟨t, ht, e1, e2, e3⟩ := exists_compatible ψ (turnCut h) (turnCutInv h) 1 hψ hψi hclose
  have ea : t.2.1 (rimLoop h) = (cutTail h ((puncturedTuple h).s 0))⁻¹ * (partnerLoop h)⁻¹ *
      cutTail h ((puncturedTuple h).s 0) := by
    rw [e2]; exact (cutLift_apply _).1
  have eb : t.2.1 (partnerLoop h) = partnerLoop h * cutTail h ((puncturedTuple h).s 0) *
      (rimLoop h)⁻¹ * (partnerLoop h * cutTail h ((puncturedTuple h).s 0))⁻¹ := by
    refine cutHom_injective ?_
    rw [← ht.1, e1, cutHom_partnerLoop, hy]
    simp only [map_mul, map_inv, p2, cutHom_partnerLoop, cutHom_rimLoop, zero_add]
    group
  have esq : ∀ v, fillHom h (t.2.1 (t.2.1 v)) = fillHom h v := by
    have e2' : ∀ v, t.2.1 v = turnCut h v := e2
    have eS : ∀ k < h, t.2.1 (cutTail h ((puncturedTuple h).s k)) =
        cutTail h ((puncturedTuple h).s k) := fun k hk => by
      rw [e2', turnCut, ((cutLift_apply _).2 k hk).2]; rfl
    refine fun v => DFunLike.congr_fun (cutGroup_ext
      (f := (fillHom h).comp (t.2.1.toMonoidHom.comp t.2.1.toMonoidHom)) (f' := fillHom h)
      ?_ (fun k hk => ?_) fun k hk => ?_) v <;>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    · simp only [ea, map_mul, map_inv, eS 0 (by omega), eb, fillHom_rimLoop]; group
    · have eX : t.2.1 (cutTail h ((puncturedTuple h).x k)) = if k = 0 then
          (cutTail h ((puncturedTuple h).s 0))⁻¹ * partnerLoop h *
            cutTail h ((puncturedTuple h).s 0) * rimLoop h * cutTail h ((puncturedTuple h).x k)
          else cutTail h ((puncturedTuple h).x k) := by
        rw [e2', turnCut, ((cutLift_apply _).2 k hk).1]; rfl
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [eX, if_pos, map_mul, map_inv, eS 0 (by omega), eb, ea, fillHom_rimLoop]; group
      · simp only [eX, if_neg hk0]
    · rw [eS k hk, eS k hk]
  have erim : t.2.1 (cutTail h ((puncturedTuple h).s 0)) = cutTail h ((puncturedTuple h).s 0) := by
    rw [show t.2.1 (cutTail h ((puncturedTuple h).s 0)) = turnCut h _ from e2 _, turnCut,
      ((cutLift_apply _).2 0 (by omega)).2]
    rfl
  refine ⟨t, ⟨ht, Equiv.swap true false, fun d => ?_⟩, e1, e3, ea, eb, esq, by
    rw [ea, map_mul, map_mul, map_inv, map_inv, erim, eb]; group⟩
  cases d
  · refine ⟨partnerLoop h * cutTail h ((puncturedTuple h).s 0), ?_⟩
    rw [Equiv.swap_apply_right]
    simp only [side, map_inv, ← cutHom_partnerLoop, ← cutHom_rimLoop, ht.1, eb, map_mul]
    group
  · refine ⟨(cutTail h ((puncturedTuple h).s 0))⁻¹, ?_⟩
    rw [Equiv.swap_apply_left]
    simp only [side, ← cutHom_partnerLoop, ← cutHom_rimLoop, ht.1, ea, map_mul, map_inv, inv_inv]

end Surface.Wajnryb
