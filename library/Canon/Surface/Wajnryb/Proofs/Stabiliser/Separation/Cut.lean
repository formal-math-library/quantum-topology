/-
The surface cut along the rim of the first hole, and automorphisms that respect it.
-/
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.Carriers
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Cutting along the rim of the first hole

The group of genus `h + 1` contains the free group of the surface cut along the rim of the first
hole, with the loop of the rim, its partner on the other side and the loops of the other holes.
Filling the first side with a point gives the group of the surface of genus `h` less a point,
filling both gives the group of that surface.  A compatible triple consists of an automorphism of
the surface, one of the cut surface and one of the smaller surface, all induced by the second.

## Main definitions

* `Surface.Wajnryb.cutHom`, `Surface.Wajnryb.fillHom`, `Surface.Wajnryb.closeHom`,
  `Surface.Wajnryb.collapseHom`.
* `Surface.Wajnryb.compatible`: the compatible triples.

## Main results

* `Surface.Wajnryb.exists_glueHom`, `Surface.Wajnryb.cutHom_injective`
* `Surface.Wajnryb.eq_one_of_conj_zpow`: a triple over a conjugation by the loop is one.
* `Surface.Wajnryb.not_isConj_rim_inv`: the loop is not conjugate to its inverse.
* `Surface.Wajnryb.Circle.shiftTriple`: the twists along the circles off the first hole.
-/

open Canon.CharacterVariety.HandlebodyDensity
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open Function

namespace Surface.Wajnryb

variable (h : ℕ)

/-- The free group of the surface cut along the rim of the first hole. -/
abbrev CutGroup : Type := FreeGroup (Option (Fin h × Bool))

/-- The loops of the other holes in the cut surface. -/
def cutTail : PuncturedGroup h →* CutGroup h := FreeGroup.map some

/-- The loop of the rim on the first side. -/
def rimLoop : CutGroup h := FreeGroup.of none

/-- The loop of the rim on the other side. -/
def partnerLoop : CutGroup h :=
  rimLoop h * cutTail h (prefixProd (puncturedTuple h).x h * (prefixProd (puncturedTuple h).y h)⁻¹)

/-- The cut surface in the surface. -/
noncomputable def cutHom : CutGroup h →* SurfaceGroup (h + 1) :=
  FreeGroup.lift fun o => o.elim ((universalTuple (h + 1)).x 0)
    fun b => puncturedHom h (universalTuple (h + 1)).tail (FreeGroup.of b)

/-- Filling the first side with a point. -/
def fillHom : CutGroup h →* PuncturedGroup h := FreeGroup.lift fun o => o.elim 1 FreeGroup.of

/-- Filling the point of the punctured surface. -/
noncomputable def closeHom : PuncturedGroup h →* SurfaceGroup h :=
  puncturedHom h (universalTuple h)

variable {h}

/-- Filling both sides. -/
noncomputable def collapseHom (h : ℕ) : CutGroup h →* SurfaceGroup h :=
  (closeHom h).comp (fillHom h)

/-- The value of the first generator. -/
@[simp] theorem cutHom_rimLoop : cutHom h (rimLoop h) = (universalTuple (h + 1)).x 0 := by
  simp [cutHom, rimLoop]

/-- The values on the other loops. -/
@[simp] theorem cutHom_cutTail (u : PuncturedGroup h) :
    cutHom h (cutTail h u) = puncturedHom h (universalTuple (h + 1)).tail u :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((cutHom h).comp (cutTail h))
    (puncturedHom h (universalTuple (h + 1)).tail) fun b => by simp [cutHom, cutTail]) u

/-- Filling forgets the first side. -/
@[simp] theorem fillHom_rimLoop : fillHom h (rimLoop h) = 1 := by simp [fillHom, rimLoop]

/-- Filling keeps the other loops. -/
@[simp] theorem fillHom_cutTail (u : PuncturedGroup h) : fillHom h (cutTail h u) = u :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((fillHom h).comp (cutTail h)) (MonoidHom.id _)
    fun b => by simp [fillHom, cutTail]) u

/-- Filling is onto. -/
theorem fillHom_surjective : Surjective (fillHom h) := fun u => ⟨_, fillHom_cutTail u⟩

/-- Collapsing forgets the rim. -/
@[simp] theorem collapseHom_rimLoop : collapseHom h (rimLoop h) = 1 := by simp [collapseHom]

/-- Collapsing keeps the other loops. -/
@[simp] theorem collapseHom_cutTail (u : PuncturedGroup h) :
    collapseHom h (cutTail h u) = closeHom h u := by simp [collapseHom]

/-- The tail of the standard tuple has no entries beyond the holes. -/
theorem isSupported_tail : IsSupported h (universalTuple (h + 1)).tail := fun k hk =>
  isSupported_universalTuple (h + 1) (k + 1) (by omega)

/-- The partner is the lower loop of the first hole. -/
theorem cutHom_partnerLoop : cutHom h (partnerLoop h) = (universalTuple (h + 1)).y 0 := by
  set U := universalTuple (h + 1)
  have hy : U.y 0 * prefixProd U.tail.y h = U.x 0 * prefixProd U.tail.x h := by
    have := relation_universalTuple (g := h + 1)
    rw [Tuple.Relation, Circle.prefixProd_succ', Circle.prefixProd_succ'] at this
    exact this
  have hx : puncturedHom h U.tail (prefixProd (puncturedTuple h).x h) = prefixProd U.tail.x h ∧
      puncturedHom h U.tail (prefixProd (puncturedTuple h).y h) = prefixProd U.tail.y h := by
    rw [map_prefixProd, map_prefixProd, ← Tuple.y_map]
    have := map_puncturedTuple (isSupported_tail (h := h))
    exact ⟨congrArg (fun P => prefixProd (Tuple.x P) h) this,
      congrArg (fun P => prefixProd (Tuple.y P) h) this⟩
  rw [partnerLoop, map_mul, cutHom_rimLoop, cutHom_cutTail, map_mul, map_inv, hx.1, hx.2,
    ← mul_assoc, ← hy, mul_inv_cancel_right]

/-- Closing is onto. -/
theorem closeHom_surjective : Surjective (closeHom h) := fun u => by
  refine MonoidHom.mem_range.1 (PresentedGroup.generated_by _ (closeHom h).range (fun j => ?_) u)
  rw [← congrFun (standard_ofStandard h
    (PresentedGroup.of (rels := {Canon.SurfaceWord.orientableWord h}))) j]
  exact ⟨(puncturedTuple h).standard h j, by
    show (closeHom h ∘ (puncturedTuple h).standard h) j = _
    rw [← Tuple.standard_map, closeHom, map_puncturedTuple (isSupported_universalTuple h)]
    rfl⟩

/-- Collapsing is onto. -/
theorem collapseHom_surjective : Surjective (collapseHom h) :=
  closeHom_surjective.comp fillHom_surjective

/-- The character that is `1` on the rim and `0` on the other loops. -/
theorem exists_rimCharacter : ∃ χ : SurfaceGroup (h + 1) →* Multiplicative ℤ,
    χ ((universalTuple (h + 1)).x 0) = Multiplicative.ofAdd 1 := by
  let P : Tuple (Multiplicative ℤ) := ⟨fun k => if k = 0 then Multiplicative.ofAdd 1 else 1, 1⟩
  have hP : P.Relation (h + 1) := prefixProd_congr fun k _ => by simp [P, Tuple.y]
  have hs : IsSupported (h + 1) P := fun k hk => ⟨if_neg (by omega), rfl⟩
  refine ⟨representationOfTuple P hP, ?_⟩
  have := congrFun (congrArg Tuple.x (map_universalTuple hP hs)) 0
  simpa [Tuple.map, P] using this

/-- The loop of the rim has infinite order. -/
theorem zpow_rim_eq_one {k : ℤ} (hk : (universalTuple (h + 1)).x 0 ^ k = 1) : k = 0 := by
  obtain ⟨χ, hχ⟩ := exists_rimCharacter (h := h)
  have := congrArg χ hk
  rw [map_zpow, hχ, map_one χ, ← toAdd_eq_zero, toAdd_zpow] at this
  simpa using this

/-- The loop of the rim is not conjugate to its inverse. -/
theorem not_isConj_rim_inv (q : SurfaceGroup (h + 1)) :
    q * (universalTuple (h + 1)).x 0 * q⁻¹ ≠ ((universalTuple (h + 1)).x 0)⁻¹ := fun hq => by
  obtain ⟨χ, hχ⟩ := exists_rimCharacter (h := h)
  have := congrArg χ hq
  rw [map_mul, map_mul, map_inv, map_inv, mul_right_comm, mul_inv_cancel, one_mul, hχ] at this
  simpa using congrArg Multiplicative.toAdd this

/-- Gluing back: over an HNN extension along the two sides the inclusion of the cut surface in
the surface is that of the base. -/
theorem exists_glueHom :
    ∃ (φ : Subgroup.zpowers (rimLoop h) ≃* Subgroup.zpowers (partnerLoop h))
      (Ψ : SurfaceGroup (h + 1) →*
        HNNExtension (CutGroup h) (Subgroup.zpowers (rimLoop h))
          (Subgroup.zpowers (partnerLoop h)) φ),
      Ψ.comp (cutHom h) = HNNExtension.of := by
  set A := Subgroup.zpowers (rimLoop h)
  set B := Subgroup.zpowers (partnerLoop h)
  have hA : Injective (zpowersHom (CutGroup h) (rimLoop h)) :=
    (injective_iff_map_eq_one _).2 fun k hk => toAdd_eq_zero.1 (zpow_rim_eq_one (h := h) (by
      simpa using congrArg (cutHom h) hk))
  have hB : Injective (zpowersHom (CutGroup h) (partnerLoop h)) :=
    (injective_iff_map_eq_one _).2 fun k hk => toAdd_eq_zero.1 (zpow_rim_eq_one (h := h) (by
      simpa [cutHom_partnerLoop, Tuple.y, conj_zpow, conj_eq_one_iff] using
        congrArg (cutHom h) hk))
  let φ : A ≃* B := ((MonoidHom.ofInjective hA).trans
      (MulEquiv.subgroupCongr (Subgroup.range_zpowersHom _))).symm.trans
    ((MonoidHom.ofInjective hB).trans (MulEquiv.subgroupCongr (Subgroup.range_zpowersHom _)))
  have hφ : (φ ⟨rimLoop h, Subgroup.mem_zpowers _⟩ : CutGroup h) = partnerLoop h := by
    have e : ((MonoidHom.ofInjective hA).trans
        (MulEquiv.subgroupCongr (Subgroup.range_zpowersHom _))).symm
          ⟨rimLoop h, Subgroup.mem_zpowers _⟩ = Multiplicative.ofAdd 1 := by
      rw [MulEquiv.symm_apply_eq]
      exact Subtype.ext (zpow_one _).symm
    simp only [φ, MulEquiv.trans_apply, e]
    exact zpow_one _
  set t : HNNExtension (CutGroup h) A B φ := HNNExtension.t
  let ι : CutGroup h →* HNNExtension (CutGroup h) A B φ := HNNExtension.of
  let T : Tuple (HNNExtension (CutGroup h) A B φ) :=
    ⟨fun k => if k = 0 then ι (rimLoop h) else ι (cutTail h ((puncturedTuple h).x (k - 1))),
      fun k => if k = 0 then t else ι (cutTail h ((puncturedTuple h).s (k - 1)))⟩
  have htail : T.tail = (puncturedTuple h).map (ι.comp (cutTail h)) :=
    tuple_ext (fun k => by simp [T, Tuple.tail, Tuple.map])
      fun k => by simp [T, Tuple.tail, Tuple.map]
  have hy0 : T.y 0 = ι (partnerLoop h) := by
    rw [← hφ, HNNExtension.equiv_eq_conj]
    simp [T, Tuple.y, t, ι]
  have hrel : T.Relation (h + 1) := by
    rw [Tuple.Relation, Circle.prefixProd_succ', Circle.prefixProd_succ', hy0]
    show ι (partnerLoop h) * prefixProd T.tail.y h = T.x 0 * prefixProd T.tail.x h
    rw [htail, Tuple.y_map, ← map_prefixProd]
    show _ = T.x 0 * prefixProd (⇑(ι.comp (cutTail h)) ∘ (puncturedTuple h).x) h
    rw [← map_prefixProd, show T.x 0 = ι (rimLoop h) from rfl]
    simp only [MonoidHom.comp_apply, ← map_mul, partnerLoop, mul_assoc, inv_mul_cancel, mul_one]
  have hsup : IsSupported (h + 1) T := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨e1, e2⟩ := isSupported_puncturedTuple h j (by omega)
    simp [T, e1, e2]
  have hmap := map_universalTuple hrel hsup
  have : (representationOfTuple T hrel).comp (cutHom h) = ι := FreeGroup.ext_hom _ _ fun o => by
    rcases o with _ | ⟨k, b⟩
    · show representationOfTuple T hrel (cutHom h (rimLoop h)) = _
      rw [cutHom_rimLoop]
      exact (congrFun (congrArg Tuple.x hmap) 0).trans rfl
    · have e1 := congrFun (congrArg Tuple.x hmap) (k + 1)
      have e2 := congrFun (congrArg Tuple.s hmap) (k + 1)
      cases b
      · simpa [cutHom, cutTail, puncturedHom, puncturedTuple, Tuple.tail, Tuple.map, T] using e1
      · simpa [cutHom, cutTail, puncturedHom, puncturedTuple, Tuple.tail, Tuple.map, T] using e2
  exact ⟨φ, _, this⟩

/-- The cut surface goes injectively into the surface. -/
theorem cutHom_injective : Injective (cutHom h) := by
  obtain ⟨φ, Ψ, hΨ⟩ := exists_glueHom (h := h)
  exact Injective.of_comp (f := Ψ)
    (by rw [← MonoidHom.coe_comp, hΨ]; exact HNNExtension.of_injective φ)

variable (h) in
/-- Automorphisms of the surface, of the cut surface and of the smaller surface. -/
abbrev CutTriple : Type :=
  MulAut (SurfaceGroup (h + 1)) × MulAut (CutGroup h) × MulAut (SurfaceGroup h)

variable (h) in
/-- The compatible triples: the automorphism of the cut surface induces the others. -/
noncomputable def compatible : Subgroup (CutTriple h) where
  carrier := {t | (∀ v, t.1 (cutHom h v) = cutHom h (t.2.1 v)) ∧
    ∀ v, t.2.2 (collapseHom h v) = collapseHom h (t.2.1 v)}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro t t' ⟨h1, h2⟩ ⟨k1, k2⟩
    exact ⟨fun v => by simp [MulAut.mul_apply, k1, h1],
      fun v => by simp [MulAut.mul_apply, k2, h2]⟩
  inv_mem' := by
    rintro t ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun v => ?_⟩ <;>
      simp only [Prod.fst_inv, Prod.snd_inv, MulAut.inv_def, MulEquiv.symm_apply_eq]
    · simp [h1]
    · simp [h2]

/-- The triple of the conjugation by an element of the cut surface. -/
noncomputable def conjTriple (v : CutGroup h) : CutTriple h :=
  (MulAut.conj (cutHom h v), MulAut.conj v, MulAut.conj (collapseHom h v))

/-- It is compatible. -/
theorem conjTriple_mem (v : CutGroup h) : conjTriple v ∈ compatible h :=
  ⟨fun w => by simp [conjTriple], fun w => by simp [conjTriple]⟩

/-- A compatible triple over a conjugation by a power of the loop of the rim is that conjugation,
and is trivial on the smaller surface. -/
theorem eq_one_of_conj_zpow {t : CutTriple h} (ht : t ∈ compatible h) {k : ℤ}
    (hk : t.1 = MulAut.conj ((universalTuple (h + 1)).x 0 ^ k)) :
    t.2.1 = MulAut.conj (rimLoop h ^ k) ∧ t.2.2 = 1 := by
  obtain ⟨h1, h2⟩ := ht
  have hα : t.2.1 = MulAut.conj (rimLoop h ^ k) := MulEquiv.ext fun v =>
    cutHom_injective (by
      rw [← h1, hk, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, map_zpow,
        cutHom_rimLoop])
  refine ⟨hα, MulEquiv.ext fun u => ?_⟩
  obtain ⟨v, rfl⟩ := collapseHom_surjective u
  rw [h2, hα, MulAut.conj_apply, map_mul, map_mul, map_inv, map_zpow, collapseHom_rimLoop,
    one_zpow, inv_one, one_mul, mul_one]
  rfl

/-- Endomorphisms of the cut surface fixing the rim compose as those of the other loops. -/
theorem cutEnd_comp (f f' : PuncturedGroup h →* PuncturedGroup h) (hf : ∀ u, f' (f u) = u) :
    ((FreeGroup.lift fun o => o.elim (rimLoop h) fun b => cutTail h (f' (FreeGroup.of b))) :
      CutGroup h →* CutGroup h).comp
      (FreeGroup.lift fun o => o.elim (rimLoop h) fun b => cutTail h (f (FreeGroup.of b))) =
      MonoidHom.id _ := by
  set L : CutGroup h →* CutGroup h :=
    FreeGroup.lift fun o => o.elim (rimLoop h) fun b => cutTail h (f' (FreeGroup.of b))
  have hL : ∀ u, L (cutTail h u) = cutTail h (f' u) := fun u =>
    DFunLike.congr_fun (FreeGroup.ext_hom (L.comp (cutTail h)) ((cutTail h).comp f')
      fun b => by simp [L, cutTail]) u
  refine FreeGroup.ext_hom _ _ fun o => ?_
  rcases o with _ | b
  · simp [L, rimLoop]
  · simpa [hL, hf] using show cutTail h (FreeGroup.of b) = FreeGroup.of (some b) by simp [cutTail]

namespace Circle

variable {σ : Circle}

/-- The automorphism of the cut surface by a twist off the first hole. -/
def cutAut (hσ : σ.Valid h) (n : ℤ) : MulAut (CutGroup h) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun o => o.elim (rimLoop h)
      fun b => cutTail h (puncturedEnd h σ n (FreeGroup.of b)))
    (FreeGroup.lift fun o => o.elim (rimLoop h)
      fun b => cutTail h (puncturedEnd h σ (-n) (FreeGroup.of b)))
    (cutEnd_comp (puncturedEnd h σ n) (puncturedEnd h σ (-n)) fun u => DFunLike.congr_fun
      (show (puncturedEnd h σ (-n)).comp (puncturedEnd h σ n) = MonoidHom.id _ by
        simpa using puncturedEnd_comp_neg hσ (-n)) u)
    (cutEnd_comp (puncturedEnd h σ (-n)) (puncturedEnd h σ n) fun u =>
      DFunLike.congr_fun (puncturedEnd_comp_neg hσ n) u)

/-- Its values on the other loops. -/
theorem cutAut_cutTail (hσ : σ.Valid h) (n : ℤ) (u : PuncturedGroup h) :
    cutAut hσ n (cutTail h u) = cutTail h (puncturedEnd h σ n u) :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((cutAut hσ n).toMonoidHom.comp (cutTail h))
    ((cutTail h).comp (puncturedEnd h σ n)) fun b => by simp [cutAut, cutTail]) u

/-- The twist along a circle off the first hole, as a triple. -/
noncomputable def shiftTriple (hσ : σ.Valid h) (n : ℤ) : CutTriple h :=
  (surfaceAut (valid_shift hσ) n, cutAut hσ n, surfaceAut hσ n)

/-- It fixes the rim. -/
theorem cutAut_rimLoop (hσ : σ.Valid h) (n : ℤ) : cutAut hσ n (rimLoop h) = rimLoop h := by
  simp [cutAut, rimLoop]

/-- Filled, it is the twist of the punctured surface. -/
theorem fillHom_cutAut (hσ : σ.Valid h) (n : ℤ) (v : CutGroup h) :
    fillHom h (cutAut hσ n v) = puncturedEnd h σ n (fillHom h v) :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((fillHom h).comp (cutAut hσ n).toMonoidHom)
    ((puncturedEnd h σ n).comp (fillHom h)) fun o => by
      rcases o with _ | b
      · show fillHom h (cutAut hσ n (rimLoop h)) = puncturedEnd h σ n (fillHom h (rimLoop h))
        rw [cutAut_rimLoop, fillHom_rimLoop, map_one]
      · show fillHom h (cutAut hσ n (FreeGroup.of (some b))) =
          puncturedEnd h σ n (fillHom h (FreeGroup.of (some b)))
        rw [show FreeGroup.of (some b) = cutTail h (FreeGroup.of b) by simp [cutTail],
          cutAut_cutTail, fillHom_cutTail, fillHom_cutTail]) v

/-- It is compatible. -/
theorem shiftTriple_mem (hσ : σ.Valid h) (hl : ∀ j, σ ≠ lower j) (n : ℤ) :
    shiftTriple hσ n ∈ compatible h := by
  set U := universalTuple (h + 1)
  set ψ := surfaceAut (valid_shift hσ) n
  have hψ : U.map ψ = σ.shift.act (h + 1) (σ.shift.center U ^ n) U := map_surfaceAut _ n
  obtain ⟨ht, h0, -⟩ := act_shift hl h (σ.shift.center U ^ n) U
  rw [← hψ] at ht h0
  rw [center_shift hl] at ht
  have hQ := map_puncturedTuple (isSupported_tail (h := h))
  have hc : (puncturedHom h U.tail).comp (puncturedEnd h σ n) =
      (ψ.toMonoidHom).comp (puncturedHom h U.tail) := puncturedHom_ext <| by
    show ((puncturedTuple h).map (puncturedEnd h σ n)).map (puncturedHom h U.tail) =
      ((puncturedTuple h).map (puncturedHom h U.tail)).map ψ
    rw [map_puncturedEnd hσ, ← act_map, map_zpow, ← center_map, hQ]
    exact ht.symm
  have hr : (closeHom h).comp (puncturedEnd h σ n) =
      ((surfaceAut hσ n).toMonoidHom).comp (closeHom h) := puncturedHom_ext <| by
    show ((puncturedTuple h).map (puncturedEnd h σ n)).map (puncturedHom h (universalTuple h)) =
      ((puncturedTuple h).map (puncturedHom h (universalTuple h))).map (surfaceAut hσ n)
    rw [map_puncturedEnd hσ, ← act_map, map_zpow, ← center_map,
      map_puncturedTuple (isSupported_universalTuple h)]
    exact (map_surfaceAut hσ n).symm
  have hfix : ψ (U.x 0) = U.x 0 := h0
  refine ⟨fun v => ?_, fun v => ?_⟩
  · refine DFunLike.congr_fun (FreeGroup.ext_hom ((ψ.toMonoidHom).comp (cutHom h))
      ((cutHom h).comp (cutAut hσ n).toMonoidHom) fun o => ?_) v
    rcases o with _ | b
    · show ψ (cutHom h (rimLoop h)) = cutHom h (cutAut hσ n (rimLoop h))
      rw [cutAut_rimLoop, cutHom_rimLoop, hfix]
    · show ψ (cutHom h (FreeGroup.of (some b))) = cutHom h (cutAut hσ n (FreeGroup.of (some b)))
      rw [show FreeGroup.of (some b) = cutTail h (FreeGroup.of b) by simp [cutTail],
        cutAut_cutTail, cutHom_cutTail, cutHom_cutTail]
      exact (DFunLike.congr_fun hc _).symm
  · show surfaceAut hσ n (closeHom h (fillHom h v)) = closeHom h (fillHom h (cutAut hσ n v))
    rw [fillHom_cutAut]
    exact (DFunLike.congr_fun hr _).symm

/-- It fixes the partner of the rim. -/
theorem cutAut_partnerLoop (hσ : σ.Valid h) (hl : ∀ j, σ ≠ lower j) (n : ℤ) :
    cutAut hσ n (partnerLoop h) = partnerLoop h := cutHom_injective <| by
  have e := (shiftTriple_mem hσ hl n).1 (partnerLoop h)
  rw [cutHom_partnerLoop] at e
  show cutHom h (cutAut hσ n (partnerLoop h)) = _
  rw [show cutHom h (cutAut hσ n (partnerLoop h)) =
    surfaceAut (valid_shift hσ) n ((universalTuple (h + 1)).y 0) from e.symm, cutHom_partnerLoop]
  obtain ⟨-, h0, h1⟩ := act_shift hl h
    (σ.shift.center (universalTuple (h + 1)) ^ n) (universalTuple (h + 1))
  rw [← map_surfaceAut (valid_shift hσ)] at h0 h1
  simp only [Tuple.y, map_mul, map_inv]
  simp only [Tuple.map, Function.comp_apply] at h0 h1
  rw [h0, h1]

end Circle

end Surface.Wajnryb
