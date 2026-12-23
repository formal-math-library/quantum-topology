import Canon.Lemmas.GroupTheory.BiOrder.Semidirect
import Canon.Lemmas.GroupTheory.MagnusOrder
import Canon.Published2.Novikov.Sanity
import Canon.Published2.RFRS.Representable
import Canon.Published2.RFRS.Rich.Sanity

/-!
# Tests for representable elements

The elements of the group ring are representable, and so is the inverse of `1 - g` for every element
`g ≠ 1` of an RFRS group. If all real characters of the group vanish at `g`, as for a commutator in
a free group, then this inverse is not representable at the first level.
-/

namespace Published2.RFRS.RepresentableSanity

open HughesFree CharacterValuation MonoidAlgebra
open scoped commutatorElement

attribute [local instance] characterTopology

section General

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D] {f : MonoidAlgebra K G →+* D}

/-- The restriction of a strongly Hughes-free homomorphism to a subgroup is strongly Hughes-free. -/
theorem isStronglyHughesFree_comp (hf : IsStronglyHughesFree f) (H : Subgroup G) :
    IsStronglyHughesFree (f.comp (mapDomainRingHom K H.subtype)) := by
  intro L s a hs ha h g hg
  refine HughesFree.Sanity.eq_zero hf (H := L.map H.subtype) (s := s) (g := fun g => (g : G))
    (a := a) (fun i hi j hj hij => hs hi hj (QuotientGroup.eq.2 ?_)) (fun i hi => ?_) ?_ hg
  · obtain ⟨l, hl, hl'⟩ := QuotientGroup.eq.1 hij
    rwa [← show l = i⁻¹ * j from Subtype.ext hl']
  · refine Subfield.closure_le.2 ?_ (ha i hi)
    rintro _ ⟨p, hp, rfl⟩
    refine Subfield.subset_closure ⟨_, fun g hg => ?_, rfl⟩
    classical
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
    exact ⟨h, hp hh, rfl⟩
  · simpa using h

/-- The elements of the group ring are representable at all characters. -/
theorem representableOver_map (hf : IsStronglyHughesFree f) (H : Subgroup G) {H' : Subgroup G}
    (φ : H' →* Multiplicative ℝ) (p : MonoidAlgebra K H) :
    RepresentableOver f H φ (f (mapDomainRingHom K H.subtype p)) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | single g k =>
    refine AddSubgroup.subset_closure ⟨g, g.2, f (.single 1 k), ?_, ?_⟩
    · simpa using IsNovikov.map (isStronglyHughesFree_comp hf H') φ (.single 1 k)
    · simp [← map_mul]

/-- At a character of the group itself the elements of the Novikov completion are representable, and
no others. -/
theorem representableOver_self_iff (hf : IsStronglyHughesFree f) {H : Subgroup G}
    {φ : H →* Multiplicative ℝ} {x : D} :
    RepresentableOver f H φ x ↔ IsNovikov (f.comp (mapDomainRingHom K H.subtype)) φ x := by
  have hf' := isStronglyHughesFree_comp hf H
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure ⟨1, one_mem _, x, h, ?_⟩⟩
  · induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, y, hy, rfl⟩ := hx
      simpa using (IsNovikov.map hf' φ (.single ⟨g, hg⟩ 1)).mul hf' hy
    | zero => simpa using IsNovikov.map hf' φ 0
    | add x y _ _ hx hy => exact hx.add hf' hy
    | neg x _ hx =>
      have h := (IsNovikov.map hf' φ (-1)).mul hf' hx
      rwa [map_neg, map_one, neg_one_mul] at h
  · rw [← one_def, map_one, one_mul]

variable {F : ℕ → Subgroup G}

/-- The elements of the group ring are representable at every level. -/
theorem representableAt_map {hF : ∀ i, F (i + 1) ≤ F i} (hf : IsStronglyHughesFree f) (n : ℕ)
    (p : MonoidAlgebra K (F 0)) :
    RepresentableAt f hF n (f (mapDomainRingHom K (F 0).subtype p)) :=
  ⟨fun _ => Set.univ, RichSanity.isRich_univ n, fun _ _ =>
    ⟨isOpen_univ, fun φ _ => ⟨trivial, representableOver_map hf _ φ p⟩⟩⟩

/-- The sum of two elements that are representable at one level is representable there. -/
theorem representableAt_add {hF : ∀ i, F (i + 1) ≤ F i} {n : ℕ} {x y : D}
    (hx : RepresentableAt f hF n x) (hy : RepresentableAt f hF n y) :
    RepresentableAt f hF n (x + y) := by
  obtain ⟨U, hU, hU'⟩ := hx
  obtain ⟨V, hV, hV'⟩ := hy
  refine ⟨fun m => U m ∩ V m, RichSanity.isRich_inter hU hV, fun m hm =>
    ⟨(hU' m hm).1.inter (hV' m hm).1, fun φ hφ => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hU' m hm).2 φ hφ.1
  obtain ⟨h3, h4⟩ := (hV' m hm).2 φ hφ.2
  exact ⟨⟨h1, h3⟩, add_mem h2 h4⟩

/-- An element that is representable at one level is representable at the next one. -/
theorem representableAt_succ {hF : ∀ i, F (i + 1) ≤ F i} {n : ℕ} {x : D}
    (hx : RepresentableAt f hF n x) : RepresentableAt f hF (n + 1) x := by
  obtain ⟨U, hU, hU'⟩ := hx
  exact ⟨U, RichSanity.isRich_succ (hU' (n + 1) (by omega)).1 hU fun φ hφ =>
    ((hU' n le_rfl).2 φ hφ).1, fun m hm => hU' m (by omega)⟩

/-- If the group is countable, then the representable elements lie in the division closure of the
group ring. -/
theorem mem_divisionClosure [Countable G] {hF : ∀ i, F (i + 1) ≤ F i} {x : D}
    (hx : Representable f hF x) : x ∈ divisionClosure f ⊤ := by
  obtain ⟨n, U, hU, hU'⟩ := hx
  obtain ⟨φ, hφ⟩ : (U n).Nonempty := Set.nonempty_iff_ne_empty.2 fun h =>
    RichSanity.not_isRich_empty n (h ▸ hU)
  refine (AddSubgroup.closure_le (divisionClosure f ⊤).toAddSubgroup).2 ?_
    ((hU' n le_rfl).2 φ hφ).2
  rintro _ ⟨g, -, y, hy, rfl⟩
  have hg : f (.single g 1) ∈ divisionClosure f ⊤ := HughesFree.Sanity.single_mem f (by trivial) 1
  refine (divisionClosure f ⊤).mul_mem hg (Subfield.closure_le.2 ?_ hy.1)
  rintro _ ⟨p, -, rfl⟩
  exact Subfield.subset_closure ⟨_, fun _ _ => trivial, rfl⟩

/-- Non-example: the square root of `2` is not representable over the rational numbers, the group
ring of the trivial group. -/
theorem not_representable_sqrt_two :
    ¬ Representable rational (F := fun _ => ⊤) (fun _ => le_rfl) √2 := fun h =>
  sqrt_two_notMem (mem_divisionClosure h)

/-- Non-example: if all real characters of a countable group vanish at the element `g ≠ 1`, then the
inverse of `1 - g` is not representable at the first level. -/
theorem not_representableAt_zero [Countable G] (hf : IsStronglyHughesFree f)
    {hF : ∀ i, F (i + 1) ≤ F i} {g : F 0} (hg : g ≠ 1) (hg' : g ∈ rationalKernel (F 0)) :
    ¬ RepresentableAt f hF 0 (1 - f (.single (g : G) 1))⁻¹ := by
  rintro ⟨U, hU, hU'⟩
  obtain ⟨φ, hφ⟩ := (RichSanity.dense_isIrrational (H := F 0)).nonempty
  have h1 := (representableOver_self_iff hf).1 ((hU' 0 le_rfl).2 φ (hU.2 φ hφ)).2
  rw [Sanity.rationalKernel_eq_iInf_ker, Subgroup.mem_iInf] at hg'
  refine (NovikovTests.isNovikov_inv_one_sub_iff (isStronglyHughesFree_comp hf (F 0)) hg).1 ?_
    (hg' φ)
  simpa using h1

/-- Let `g` be an element of the term `F n` of an RFRS filtration at which some real character of
`F n` does not vanish. Then the inverse of `1 - g` is representable at level `n`. -/
theorem representableAt_inv_one_sub (hf : IsStronglyHughesFree f) (hF : IsFiltration F) {n : ℕ}
    {g : F n} (hg : g ∉ rationalKernel (F n)) :
    RepresentableAt f hF.succ_le n (1 - f (.single (g : G) 1))⁻¹ := by
  have hk (m : ℕ) : (F m).index ≠ 0 := (hF.finiteIndex m).index_ne_zero
  have hmem (m : ℕ) : (g : G) ^ (F m).index ∈ F m :=
    have := hF.normal m
    Subgroup.pow_index_mem _ _
  have hU (m : ℕ) : IsOpen {φ : F m →* Multiplicative ℝ | φ ⟨_, hmem m⟩ ≠ 1} :=
    isOpen_ne.preimage (continuous_character_apply _)
  have hpow (φ : F n →* Multiplicative ℝ) : φ ⟨_, hmem n⟩ ≠ 1 ↔ φ g ≠ 1 := by
    rw [show (⟨_, hmem n⟩ : F n) = g ^ (F n).index from rfl, map_pow, Ne,
      pow_eq_one_iff_left (hk n)]
  refine ⟨fun m => {φ | φ ⟨_, hmem m⟩ ≠ 1}, ?_, fun m hm => ⟨hU m, fun φ hφ => ⟨?_, ?_⟩⟩⟩
  · cases n with
    | zero => exact ⟨hU 0, fun φ hφ => (hpow φ).2 fun h => hg (hφ h)⟩
    | succ n =>
      rw [Sanity.rationalKernel_eq_iInf_ker, Subgroup.mem_iInf, not_forall] at hg
      obtain ⟨ψ, hψ⟩ := hg
      exact RichSanity.isRich_of_dense (hU _) (dense_character_ne_one ((hpow ψ).2 hψ))
  · intro h
    have h1 : (⟨_, hmem m⟩ : F m) ^ (F (m + 1)).index =
        (⟨_, hF.succ_le m (hmem (m + 1))⟩ : F m) ^ (F m).index :=
      Subtype.ext (pow_right_comm (g : G) _ _)
    have h2 := congrArg φ h1
    rw [map_pow, map_pow, show φ ⟨_, hF.succ_le m (hmem (m + 1))⟩ = 1 from h, one_pow,
      pow_eq_one_iff_left (hk _)] at h2
    exact hφ h2
  · have hne : (⟨_, hmem m⟩ : F m) ≠ 1 := fun h => hφ (h ▸ map_one φ)
    have hpow (j : ℕ) : f (.single (g : G) 1) ^ j = f (.single ((g : G) ^ j) 1) := by
      rw [← map_pow, single_pow, one_pow]
    have h0 : 1 - f (.single (g : G) 1) ^ (F m).index ≠ 0 := by
      rw [hpow, ← map_one f, ← map_sub, Ne, map_eq_zero_iff f (HughesFree.Sanity.injective hf),
        sub_eq_zero, one_def]
      intro h1
      have h2 := DFunLike.congr_fun (congrArg coeff h1) 1
      rw [coeff_single, coeff_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne fun h : (1 : G) = (g : G) ^ _ => hne (Subtype.ext h.symm)] at h2
      exact one_ne_zero h2
    have h : (1 - f (.single (g : G) 1))⁻¹ = ∑ j ∈ Finset.range (F m).index,
        f (.single ((g : G) ^ j) 1) * (1 - f.comp (mapDomainRingHom K (F m).subtype)
          (.single ⟨_, hmem m⟩ 1))⁻¹ := by
      have h1 : f.comp (mapDomainRingHom K (F m).subtype) (.single ⟨_, hmem m⟩ 1) =
          f (.single (g : G) 1) ^ (F m).index := by
        rw [hpow]
        simp
      have h2 : 1 - f (.single (g : G) 1) ≠ 0 := fun h2 => h0 (by
        rw [← sub_eq_zero.1 h2, one_pow, sub_self])
      rw [h1, ← Finset.sum_mul, Finset.sum_congr rfl fun j _ => (hpow j).symm,
        eq_mul_inv_iff_mul_eq₀ h0, ← mul_neg_geom_sum, inv_mul_cancel_left₀ h2]
    rw [h]
    exact sum_mem fun j _ => AddSubgroup.subset_closure ⟨_, hF.zero.ge trivial, _,
      (NovikovTests.isNovikov_inv_one_sub_iff (isStronglyHughesFree_comp hf (F m)) hne).2 hφ, rfl⟩

/-- The inverse of `1 - g`, for an element `g ≠ 1` of an RFRS group, is representable. -/
theorem representable_inv_one_sub (hf : IsStronglyHughesFree f) (hF : IsFiltration F) {g : G}
    (hg : g ≠ 1) : Representable f hF.succ_le (1 - f (.single g 1))⁻¹ := by
  obtain ⟨n, hn, hn'⟩ : ∃ n, ∃ h : g ∈ F n, (⟨g, h⟩ : F n) ∉ rationalKernel (F n) := by
    by_contra! h
    have h1 (n : ℕ) : g ∈ F n := by
      induction n with
      | zero => exact hF.zero.ge trivial
      | succ n ih => exact hF.rationalKernel_le n (h n ih)
    exact hg ((Subgroup.eq_bot_iff_forall _).1 hF.iInf_eq_bot g (Subgroup.mem_iInf.2 h1))
  exact ⟨n, representableAt_inv_one_sub hf hF hn'⟩

end General

section Examples

/-- Example: the inverse of `1 - t`, for a generator `t` of the integers, is representable at every
level of the filtration by the subgroups `2 ^ i ℤ`. -/
theorem representableAt_int (n : ℕ) : RepresentableAt (F := RichSanity.intChain) laurent
    Sanity.isFiltration_int.succ_le n (1 - laurent (.single (.ofAdd 1) 1))⁻¹ := by
  induction n with
  | zero =>
    refine representableAt_inv_one_sub (g := ⟨.ofAdd 1, Sanity.isFiltration_int.zero.ge trivial⟩)
      isStronglyHughesFree_laurent Sanity.isFiltration_int ?_
    rw [Sanity.rationalKernel_eq_iInf_ker, Subgroup.mem_iInf, not_forall]
    refine ⟨(AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)).comp (Subgroup.subtype _),
      fun h => ?_⟩
    exact one_ne_zero (α := ℝ) (Int.cast_one.symm.trans h)
  | succ n ih => exact representableAt_succ ih

/-- The rational group ring of a free group has a strongly Hughes-free embedding in a division ring:
the order of the Magnus expansions makes the group bi-ordered. -/
theorem exists_isStronglyHughesFree_freeGroup (X : Type) [LinearOrder X] :
    ∃ (D : Type) (_ : DivisionRing D) (f : MonoidAlgebra ℚ (FreeGroup X) →+* D),
      IsStronglyHughesFree f := by
  obtain ⟨o, hl, hr⟩ := Group.BiOrder.exists_linearOrder (G := FreeGroup X)
    ⟨fun a b => FreeGroup.SeriesLT (FreeGroup.magnus ℤ X a).val (FreeGroup.magnus ℤ X b).val,
      { trichotomous := fun a b h1 h2 =>
          ((FreeGroup.magnus_seriesLT_trichotomy a b).resolve_left h1).resolve_right h2
        irrefl := fun _ => FreeGroup.seriesLT_irrefl _
        trans := fun _ _ _ h1 h2 => h1.trans h2 },
      fun f _ _ h => FreeGroup.magnus_seriesLT_mul_left f h,
      fun f _ _ h => FreeGroup.magnus_seriesLT_mul_right f h⟩
  exact ⟨_, _, _, HughesFree.Sanity.isStronglyHughesFree_malcevNeumann _ ℚ⟩

/-- Example: let `c` be the commutator of the generators of a free group of rank two. In a division
ring around the rational group ring the inverse of `1 - c` is representable along every RFRS
filtration, but not at the first level. -/
theorem exists_representable_not_representableAt_zero :
    ∃ (D : Type) (_ : DivisionRing D) (f : MonoidAlgebra ℚ (FreeGroup Bool) →+* D)
      (F : ℕ → Subgroup (FreeGroup Bool)) (hF : IsFiltration F) (x : D),
        IsStronglyHughesFree f ∧ Representable f hF.succ_le x ∧
          ¬ RepresentableAt f hF.succ_le 0 x := by
  obtain ⟨D, _, f, hf⟩ := exists_isStronglyHughesFree_freeGroup Bool
  obtain ⟨F, hF⟩ := Sanity.isRFRS_freeGroup (X := Bool)
  let c : FreeGroup Bool := ⁅FreeGroup.of true, FreeGroup.of false⁆
  have hc : c ≠ 1 := by decide
  refine ⟨D, _, f, F, hF, (1 - f (.single c 1))⁻¹, hf, representable_inv_one_sub hf hF hc, ?_⟩
  refine not_representableAt_zero hf (g := ⟨c, hF.zero.ge trivial⟩) (fun h => hc ?_) ?_
  · exact congrArg Subtype.val h
  · rw [Sanity.rationalKernel_eq_iInf_ker, Subgroup.mem_iInf]
    exact fun φ => Abelianization.commutator_subset_ker φ (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (⟨FreeGroup.of true, hF.zero.ge trivial⟩ : F 0))
      (Subgroup.mem_top ⟨FreeGroup.of false, hF.zero.ge trivial⟩))

end Examples

end Published2.RFRS.RepresentableSanity
