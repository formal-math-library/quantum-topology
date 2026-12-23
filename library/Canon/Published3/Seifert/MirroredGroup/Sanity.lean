/-
Tests of the presentations of the orbifold groups of Seifert fibre spaces with mirrors.
-/
import Canon.Published3.Seifert.BorderedGroup.Sanity
import Canon.Published3.Seifert.MirroredGroup
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The group of a Seifert fibre space with mirrors in its boundary, tested

Without mirrors the group is that of the Seifert fibre space, and in general it has that group as a
retract.  The groups of a solid torus with a boundary that is a mirror and of a solid torus with two
annuli as mirrors are as they should be.
-/

namespace Published3.MirroredGroupSanity

open Published3.Seifert MirroredGroup Multiplicative
open BorderedGroup (fibre boundaryLoop)

section General

variable {o : Bool} {g n r : ℕ} {p : Fin r → ℕ × ℤ} {μ : Fin n → Option ℕ}

/-- A reflection has order two and commutes with the regular fibres. -/
theorem reflection_sq (j : Fin n) (i : Fin ((μ j).getD 1)) :
    (reflection j i : MirroredGroup o g p μ) ^ 2 = 1 ∧
      Commute (reflection j i : MirroredGroup o g p μ) (ofBordered fibre) := by
  constructor
  · have h := PresentedGroup.one_of_mem (rels := mirroredRelators o g p μ)
      (Set.mem_union_right _ ⟨⟨j, i⟩, Or.inl rfl⟩)
    rwa [map_pow] at h
  · have h := PresentedGroup.one_of_mem (rels := mirroredRelators o g p μ)
      (Set.mem_union_right _ ⟨⟨j, i⟩, Or.inr (Or.inl rfl)⟩)
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h

/-- The reflection in a boundary torus commutes with the group of the torus. -/
theorem commute_torus {j : Fin n} (hj : μ j = none) (i : Fin ((μ j).getD 1))
    {x : BorderedGroup o g n p} (hx : x ∈ BorderedGroup.boundarySubgroup j) :
    Commute (reflection j i : MirroredGroup o g p μ) (ofBordered x) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain rfl | rfl := hx
    · have h := PresentedGroup.one_of_mem (rels := mirroredRelators o g p μ)
        (Set.mem_union_right _ ⟨⟨j, i⟩, Or.inr (Or.inr ⟨hj, rfl⟩)⟩)
      rwa [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
        mul_inv_eq_iff_eq_mul] at h
    · exact (reflection_sq j i).2
  | one => exact (map_one (ofBordered (μ := μ))).symm ▸ Commute.one_right _
  | mul x y _ _ hx hy => exact (map_mul (ofBordered (μ := μ)) x y).symm ▸ hx.mul_right hy
  | inv x _ hx => exact (map_inv (ofBordered (μ := μ)) x).symm ▸ hx.inv_right

/-- The value of `ofBordered` on a generator. -/
theorem ofBordered_of (x : Option (Generator g (r + n) o)) :
    (ofBordered (PresentedGroup.of x : BorderedGroup o g n p) : MirroredGroup o g p μ) =
      PresentedGroup.of (.inl x) :=
  PresentedGroup.toGroup.of _

/-- A homomorphism from the group of the Seifert fibre space extends by elements that satisfy the
relations of the reflections. -/
theorem exists_hom {G : Type*} [Group G] (f : BorderedGroup o g n p →* G)
    (s : ∀ j, Fin ((μ j).getD 1) → G) (h1 : ∀ j i, s j i ^ 2 = 1)
    (h2 : ∀ j i, Commute (s j i) (f fibre))
    (h3 : ∀ j i, μ j = none → Commute (s j i) (f (boundaryLoop j))) :
    ∃ F : MirroredGroup o g p μ →* G, F.comp ofBordered = f ∧
      ∀ j i, F (reflection j i) = s j i := by
  set v : Option (Generator g (r + n) o) ⊕ (Σ j, Fin ((μ j).getD 1)) → G :=
    Sum.elim (fun x => f (PresentedGroup.of x)) fun x => s x.1 x.2
  have hf : (FreeGroup.lift v).comp (FreeGroup.map Sum.inl) = f.comp (PresentedGroup.mk _) :=
    FreeGroup.ext_hom _ _ fun x => by simp [v, PresentedGroup.of]
  have hr : ∀ w ∈ mirroredRelators o g p μ, FreeGroup.lift v w = 1 := by
    rintro _ (⟨w, hw, rfl⟩ | ⟨x, rfl | rfl | ⟨hx, rfl⟩⟩)
    · rw [← MonoidHom.comp_apply, hf, MonoidHom.comp_apply, PresentedGroup.one_of_mem hw, map_one]
    · simpa using! h1 x.1 x.2
    · simpa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using! (h2 x.1 x.2).eq
    · simpa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using! (h3 x.1 x.2 hx).eq
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.ext fun x =>
    (congrArg _ (ofBordered_of x)).trans (PresentedGroup.toGroup.of hr),
    fun j i => PresentedGroup.toGroup.of hr⟩

/-- Two homomorphisms are equal if they agree on the group of the Seifert fibre space and on the
reflections. -/
theorem hom_ext {G : Type*} [Group G] {f f' : MirroredGroup o g p μ →* G}
    (h : f.comp ofBordered = f'.comp ofBordered)
    (h' : ∀ j i, f (reflection j i) = f' (reflection j i)) : f = f' := by
  refine PresentedGroup.ext ?_
  rintro (x | ⟨j, i⟩)
  · have hx := DFunLike.congr_fun h (PresentedGroup.of x)
    rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, ofBordered_of] at hx
  · exact h' j i

/-- The group of the Seifert fibre space is a retract: the reflections go to `1`. -/
theorem exists_retraction : ∃ F : MirroredGroup o g p μ →* BorderedGroup o g n p,
    (∀ x, F (ofBordered x) = x) ∧ ∀ j i, F (reflection j i) = 1 := by
  obtain ⟨F, hF, hF'⟩ := exists_hom (μ := μ) (MonoidHom.id (BorderedGroup o g n p)) (fun _ _ => 1)
    (fun _ _ => one_pow 2) (fun _ _ => Commute.one_left _) fun _ _ _ => Commute.one_left _
  exact ⟨F, DFunLike.congr_fun hF, hF'⟩

/-- The reflections reverse the orientation. -/
theorem exists_parity : ∃ F : MirroredGroup o g p μ →* ℤˣ,
    (∀ x, F (ofBordered x) = 1) ∧ ∀ j i, F (reflection j i) = -1 := by
  obtain ⟨F, hF, hF'⟩ := exists_hom (o := o) (g := g) (p := p) (μ := μ) 1
    (fun _ _ => (-1 : ℤˣ)) (fun _ _ => by simp) (fun _ _ => Commute.all _ _)
    fun _ _ _ => Commute.all _ _
  exact ⟨F, DFunLike.congr_fun hF, hF'⟩

/-- Without mirrors the group is that of the Seifert fibre space. -/
theorem bijective_ofBordered : Function.Bijective
    (ofBordered : BorderedGroup o g n p →* MirroredGroup o g p fun _ => some 0) := by
  obtain ⟨F, hF, -⟩ := exists_retraction (o := o) (g := g) (p := p) (μ := fun _ : Fin n => some 0)
  refine ⟨Function.LeftInverse.injective hF, Function.RightInverse.surjective (g := F)
    (DFunLike.congr_fun (hom_ext (f := ofBordered.comp F) (f' := MonoidHom.id _)
      (MonoidHom.ext fun x => congrArg ofBordered (hF x)) fun _ i => i.elim0))⟩

end General

section Values

/-- An element of order two is the image of `-1` under a homomorphism. -/
theorem exists_units_hom {G : Type*} [Group G] {s : G} (hs : s ^ 2 = 1) :
    ∃ u : ℤˣ →* G, u (-1) = s := by
  rw [pow_two] at hs
  refine ⟨⟨⟨fun x => if x = 1 then 1 else s, if_pos rfl⟩, fun x y => ?_⟩, rfl⟩
  rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;> simp [hs]

/-- **A solid torus whose boundary is a mirror**, fibred with one exceptional fibre: its group is
the product of the group of a disc whose boundary is a mirror with that of a circle. -/
theorem exists_mirrored_solidTorus {α : ℕ} {β : ℤ} (h : IsCoprime (α : ℤ) β) :
    ∃ e : MirroredGroup true 0 ![(α, β)] ![none] ≃* ℤˣ × Multiplicative ℤ,
      e (reflection 0 (0 : Fin 1)) = (-1, 1) ∧ e (ofBordered fibre) = (1, ofAdd (α : ℤ)) ∧
        e (ofBordered (boundaryLoop 0)) = (1, ofAdd β) := by
  obtain ⟨a, h1, h2⟩ := BorderedGroupSanity.exists_solidTorus h
  obtain ⟨F, hF, hF'⟩ := exists_hom (μ := ![none]) ((MonoidHom.inr ℤˣ _).comp a.toMonoidHom)
    (fun _ _ => (-1, 1)) (fun _ _ => by simp) (fun _ _ => Commute.all _ _)
    fun _ _ _ => Commute.all _ _
  have hF0 (x) : F (ofBordered x) = (1, a x) := DFunLike.congr_fun hF x
  obtain ⟨u, hu⟩ := exists_units_hom
    (reflection_sq (o := true) (g := 0) (p := ![(α, β)]) (μ := ![none]) 0 (0 : Fin 1)).1
  have hx (x : BorderedGroup true 0 1 ![(α, β)]) : x ∈ BorderedGroup.boundarySubgroup 0 := by
    obtain ⟨t, s, hts⟩ := h
    have hx : x = fibre ^ ((a x).toAdd * t) * boundaryLoop 0 ^ ((a x).toAdd * s) := by
      apply a.injective
      rw [map_mul, map_zpow, map_zpow, h1, h2]
      refine toAdd.injective ?_
      simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
      linear_combination -(a x).toAdd * hts
    have hf : (fibre : BorderedGroup true 0 1 ![(α, β)]) ∈ BorderedGroup.boundarySubgroup 0 :=
      Subgroup.subset_closure (Or.inr rfl)
    have hy : (boundaryLoop 0 : BorderedGroup true 0 1 ![(α, β)]) ∈
      BorderedGroup.boundarySubgroup 0 := Subgroup.subset_closure (Or.inl rfl)
    exact hx ▸ mul_mem (zpow_mem hf _) (zpow_mem hy _)
  set k := u.noncommCoprod ((ofBordered (μ := ![none])).comp a.symm.toMonoidHom) fun i x => by
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact (map_one u).symm ▸ Commute.one_left _
    · exact hu ▸ commute_torus rfl _ (hx _)
  have hk (i x) : k (i, x) = u i * ofBordered (a.symm x) := rfl
  refine ⟨MonoidHom.toMulEquiv F k (hom_ext (MonoidHom.ext fun x => ?_) fun j i => ?_)
    (MonoidHom.ext fun v => ?_), hF' 0 (0 : Fin 1), (hF0 _).trans (congrArg _ h1),
    (hF0 _).trans (congrArg _ h2)⟩
  · refine (congrArg k (hF0 x)).trans ((hk _ _).trans ?_)
    rw [map_one, one_mul, a.symm_apply_apply]
    rfl
  · fin_cases j
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (congrArg k (hF' 0 (0 : Fin 1))).trans ((hk _ _).trans ?_)
    rw [map_one, map_one, mul_one]
    exact hu
  · obtain ⟨i, x⟩ := v
    refine (congrArg F (hk i x)).trans ?_
    rw [map_mul, hF0, a.apply_symm_apply]
    rcases Int.units_eq_one_or i with rfl | rfl
    · simp
    · rw [hu, hF' 0 (0 : Fin 1)]
      simp

/-- Two elements of order two are the images of two neighbouring reflections of the line under a
homomorphism from the infinite dihedral group. -/
theorem exists_dihedral_hom {G : Type*} [Group G] {s t : G} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    ∃ u : DihedralGroup 0 →* G, u (.sr 0) = s ∧ u (.sr 1) = t := by
  rw [pow_two] at hs ht
  have hst : s * (s * t) * s = (s * t)⁻¹ := by
    rw [mul_inv_rev, ← eq_inv_of_mul_eq_one_left hs, ← eq_inv_of_mul_eq_one_left ht, ← mul_assoc,
      hs, one_mul]
  have hz (i : ℤ) : (s * t) ^ i * s = s * (s * t) ^ (-i) := by
    have h := conj_zpow (i := -i) (a := s) (b := s * t)
    rw [← eq_inv_of_mul_eq_one_left hs, hst, inv_zpow', neg_neg] at h
    rw [h, mul_assoc, hs, mul_one]
  refine ⟨⟨⟨fun x => match x with
    | .r i => (s * t) ^ (show ℤ from i)
    | .sr i => s * (s * t) ^ (show ℤ from i), zpow_zero _⟩, fun x y => ?_⟩, ?_, ?_⟩
  · rcases x with i | i <;> rcases y with j | j <;> change ℤ at i j
    · exact zpow_add (s * t) i j
    · change s * (s * t) ^ (j - i) = (s * t) ^ i * (s * (s * t) ^ j)
      rw [← mul_assoc, hz, mul_assoc, ← zpow_add, neg_add_eq_sub]
    · exact (congrArg (s * ·) (zpow_add (s * t) i j)).trans (mul_assoc _ _ _).symm
    · change (s * t) ^ (j - i) = s * (s * t) ^ i * (s * (s * t) ^ j)
      rw [mul_assoc, ← mul_assoc (_ ^ _) s, hz, mul_assoc, ← mul_assoc s s, hs, one_mul,
        ← zpow_add, neg_add_eq_sub]
  · exact (congrArg (s * ·) (zpow_zero (s * t))).trans (mul_one s)
  · change s * (s * t) ^ (1 : ℤ) = t
    rw [zpow_one, ← mul_assoc, hs, one_mul]

/-- Homomorphisms from the infinite dihedral group are equal if they agree on two neighbouring
reflections of the line. -/
theorem dihedral_hom_ext {G : Type*} [Group G] {f g : DihedralGroup 0 →* G}
    (h0 : f (.sr 0) = g (.sr 0)) (h1 : f (.sr 1) = g (.sr 1)) : f = g := by
  have hr (i : ℤ) : f (.r i) = g (.r i) := by
    have h : (DihedralGroup.r i : DihedralGroup 0) = (.sr 0 * .sr 1) ^ i := by
      rw [DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.r_one_zpow]
      rfl
    rw [h, map_zpow, map_zpow, map_mul, map_mul, h0, h1]
  refine MonoidHom.ext fun x => ?_
  rcases x with i | i
  · exact hr i
  · rw [show (DihedralGroup.sr i : DihedralGroup 0) = .sr 0 * .r i by simp, map_mul, map_mul, h0]
    exact congrArg _ (hr i)

/-- **A solid torus with two annuli as mirrors**: its group is the product of the group of a disc
with two arcs as mirrors, an infinite dihedral group, with that of a circle. -/
theorem exists_two_annuli :
    ∃ e : MirroredGroup true 0 ![(1, 0)] ![some 2] ≃* DihedralGroup 0 × Multiplicative ℤ,
      e (reflection 0 (0 : Fin 2)) = (.sr 0, 1) ∧ e (reflection 0 (1 : Fin 2)) = (.sr 1, 1) ∧
        e (ofBordered fibre) = (1, ofAdd 1) := by
  obtain ⟨a, h1, h2⟩ := BorderedGroupSanity.exists_solidTorus (α := 1) (β := 0) isCoprime_one_left
  obtain ⟨F, hF, hF'⟩ := exists_hom (μ := ![some 2])
    ((MonoidHom.inr (DihedralGroup 0) _).comp a.toMonoidHom)
    (fun j i => (.sr (i : ℕ), 1)) (fun j i => by simp [pow_two])
    (fun _ _ => by simp [commute_iff_eq]) fun _ _ _ => by simp [commute_iff_eq]
  have hF0 (x) : F (ofBordered x) = (1, a x) := DFunLike.congr_fun hF x
  let s (i : Fin 2) : MirroredGroup true 0 ![(1, 0)] ![some 2] := reflection 0 i
  have hs (i) : s i ^ 2 = 1 ∧ Commute (s i) (ofBordered fibre) :=
    reflection_sq (μ := ![some 2]) 0 i
  obtain ⟨u, hu, hu'⟩ := exists_dihedral_hom (hs 0).1 (hs 1).1
  have hf (x) : (x : BorderedGroup true 0 1 ![(1, 0)]) = fibre ^ (a x).toAdd := a.injective <| by
    rw [map_zpow, h1, ← ofAdd_zsmul]
    simp
  set k := u.noncommCoprod ((ofBordered (μ := ![some 2])).comp a.symm.toMonoidHom) fun d x => by
    set c := ofBordered (μ := ![some 2]) (a.symm x) with hc
    have hc : c = ofBordered fibre ^ x.toAdd := by
      rw [hc, hf (a.symm x), map_zpow, a.apply_symm_apply]
    have hc' (i) : s i = c * s i * c⁻¹ := by
      rw [hc, ← ((hs i).2.zpow_right x.toAdd).eq, mul_inv_cancel_right]
    have hd : u = (MulAut.conj c).toMonoidHom.comp u := dihedral_hom_ext
      (hu.trans ((hc' 0).trans (congrArg (MulAut.conj c) hu.symm)))
      (hu'.trans ((hc' 1).trans (congrArg (MulAut.conj c) hu'.symm)))
    exact (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hd d).symm).symm
  have hk (i x) : k (i, x) = u i * ofBordered (a.symm x) := rfl
  refine ⟨MonoidHom.toMulEquiv F k (hom_ext (MonoidHom.ext fun x => ?_) fun j i => ?_)
    (MonoidHom.ext fun v => ?_), hF' 0 (0 : Fin 2), hF' 0 (1 : Fin 2), (hF0 _).trans
    (congrArg _ h1)⟩
  · refine (congrArg k (hF0 x)).trans ((hk _ _).trans ?_)
    rw [map_one, one_mul, a.symm_apply_apply]
    rfl
  · fin_cases j
    refine (congrArg k (hF' 0 i)).trans ((hk _ _).trans ?_)
    rw [map_one, map_one, mul_one]
    have h (i : Fin 2) : u (.sr (i : ℕ)) = s i := by
      fin_cases i
      exacts [hu, hu']
    exact h i
  · obtain ⟨i, x⟩ := v
    refine (congrArg F (hk i x)).trans ?_
    rw [map_mul, hF0, a.apply_symm_apply]
    have h : (F.comp u) = MonoidHom.inl _ _ :=
      dihedral_hom_ext ((congrArg F hu).trans (hF' 0 (0 : Fin 2)))
        ((congrArg F hu').trans (hF' 0 (1 : Fin 2)))
    rw [show F (u i) = (i, 1) from DFunLike.congr_fun h i]
    simp

/-- A reflection in an annulus need not commute with the boundary circle of the base. -/
theorem not_commute_annulus : ¬ Commute
    (reflection 0 (0 : Fin 1) : MirroredGroup true 0 ![(2, 1)] ![some 1])
    (ofBordered (boundaryLoop 0)) := by
  obtain ⟨a, h1, h2⟩ := BorderedGroupSanity.exists_solidTorus (α := 2) (β := 1) isCoprime_one_right
  set f := (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)).comp a.toMonoidHom
  have hf : f fibre = 1 := (congrArg (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) h1).trans
    (by decide)
  obtain ⟨F, hF, hF'⟩ := exists_hom (μ := ![some 1]) f (fun _ _ => Equiv.swap 1 2)
    (fun _ _ => by decide) (fun _ _ => hf ▸ Commute.one_right _) fun j _ h => by
      fin_cases j
      cases h
  intro h
  have h' := (h.map F).eq
  rw [hF' 0 (0 : Fin 1), show F (ofBordered (boundaryLoop 0)) = Equiv.swap 0 1 from
    (DFunLike.congr_fun hF _).trans ((congrArg _ h2).trans (zpow_one _))] at h'
  exact absurd h' (by decide)

end Values

end Published3.MirroredGroupSanity
