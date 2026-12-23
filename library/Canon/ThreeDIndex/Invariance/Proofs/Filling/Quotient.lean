/-
The tetrahedra of an equivariant layout up to the group.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Slim

/-!
# Quotients of equivariant layouts

A simplex of a cell is numbered positively, a flat tetrahedron in one of two orders of its flip, so
that for every side the form given by the determinant has a fixed sign on the far side.  Then every
gluing is an odd permutation.  An equivariant layout has finitely many tetrahedra up to the group,
and their sides are paired by the gluings.

## Main definitions

* `SpineCalculus.Filling.IsNumbering`: the numberings.
* `SpineCalculus.Filling.Layout.OrbitData`: glued representatives of the tetrahedra.

## Main results

* `SpineCalculus.Filling.IsLayout.sign_eq_neg_one`: gluings are odd.
* `SpineCalculus.Filling.Layout.IsEquivariant.exists_orbitData`, `nonempty_orbitData`: given
  representatives are glued, and representatives exist.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells SpineCalculus.EpsteinPenner

namespace SpineCalculus.Filling

variable {ι G : Type*} [Group G] [MulAction G ι] {S : Sites ι} {ρ : S.Action G} {L : Layout ι}

/-- The determinant of four numbered sites as a function of the vector at one place. -/
def sideForm (S : Sites ι) (v : Fin 4 → ι) (a : Fin 4) : Space →ₗ[ℝ] ℝ :=
  frameBasis.det.toMultilinearMap.toLinearMap (S.site ∘ v) a

/-- The form of a side as a determinant. -/
theorem sideForm_apply (v : Fin 4 → ι) (a : Fin 4) (x : Space) :
    sideForm S v a x = coneDet (update (S.site ∘ v) a x) := rfl

/-- The form of a side at the sites: the determinant at the apex and zero on the side. -/
theorem sideForm_site (v : Fin 4 → ι) (a b : Fin 4) :
    sideForm S v a (S.site (v b)) = if b = a then coneDet (S.site ∘ v) else 0 := by
  rw [sideForm_apply]
  split_ifs with h
  · subst h
    exact congrArg coneDet (update_eq_self _ _)
  · exact frameBasis.det.map_eq_zero_of_eq _
      (by rw [update_self, update_of_ne h, comp_apply]) h

/-- Renumbering multiplies the form of a side by the sign. -/
theorem sideForm_comp (v : Fin 4 → ι) (π : Equiv.Perm (Fin 4)) (a : Fin 4) (x : Space) :
    sideForm S (v ∘ π) a x = (Equiv.Perm.sign π : ℤ) * sideForm S v (π a) x := by
  have h : update (S.site ∘ (v ∘ π)) a x = update (S.site ∘ v) (π a) x ∘ π := by
    funext b
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [update_of_ne hb, update_of_ne fun e => hb (π.injective e)]
  rw [sideForm_apply, h, coneDet_comp, sideForm_apply]

/-- If one site is a combination of the others, the forms of the sides are proportional. -/
theorem sideForm_combination (v : Fin 4 → ι) {a b : Fin 4} (hab : a ≠ b) {r : Fin 4 → ℝ}
    (hrb : r b = 0) (hr : S.site (v b) = ∑ i, r i • S.site (v i)) (x : Space) :
    sideForm S v a x = -(r a * sideForm S v b x) := by
  set w := S.site ∘ v
  set E := frameBasis.det.toMultilinearMap.toLinearMap (update w a x) b
  have hE : ∀ y, E y = coneDet (update (update w a x) b y) := fun _ => rfl
  have hb : E (w b) = sideForm S v a x := by
    rw [hE, sideForm_apply]
    congr 1
    funext i
    rcases eq_or_ne i b with rfl | hi
    · simp [update_of_ne hab.symm, w]
    · simp [update_of_ne hi, w]
  have hzero : ∀ i, i ≠ a → i ≠ b → E (w i) = 0 := fun i hia hib =>
    frameBasis.det.map_eq_zero_of_eq _
      (by rw [update_of_ne hib, update_of_ne hia, update_self]) hib
  have ha : E (w a) = -sideForm S v b x := by
    rw [hE, sideForm_apply]
    have h : update (update w a x) b (w a) = update w b x ∘ Equiv.swap a b := by
      funext i
      rcases eq_or_ne i b with rfl | hib
      · simp [update_of_ne hab, w]
      rcases eq_or_ne i a with rfl | hia
      · simp [update_of_ne hib]
      · simp [update_of_ne hib, update_of_ne hia, Equiv.swap_apply_of_ne_of_ne hia hib, w]
    rw [h, coneDet_comp, Equiv.Perm.sign_swap hab]
    simp [w]
  rw [← hb, show w b = ∑ i, r i • w i from hr, map_sum, Finset.sum_eq_single a, map_smul, ha,
    smul_eq_mul, mul_neg]
  · intro i _ hia
    rcases eq_or_ne i b with rfl | hib
    · rw [hrb, zero_smul, map_zero]
    · rw [map_smul, hzero i hia hib, smul_zero]
  · simp

include ρ in
/-- Moving the sites multiplies the form of a side by the determinant. -/
theorem sideForm_smul (g : G) (v : Fin 4 → ι) (a : Fin 4) (x : Space) :
    sideForm S (fun i => g • v i) a (ρ.rep g x) =
      LinearMap.det (ρ.rep g) * sideForm S v a x := by
  rw [sideForm_apply, sideForm_apply, ← coneDet_map, comp_update]
  congr 2
  exact funext fun i => (ρ.rep_site g (v i)).symm

variable [DecidableEq ι]

/-- An order of the vertices of a tetrahedron: positive for a simplex; for a flat tetrahedron one
of the two orders of the flip, chosen by the cell below. -/
def IsNumbering (S : Sites ι) (L : Layout ι) : Node ι → (Fin 4 → ι) → Prop
  | Sum.inl (_, s), v => Finset.univ.image v = s ∧ 0 < coneDet (S.site ∘ v)
  | Sum.inr (F, j), v => (v = L.flip F j ∨ v = L.flip F j ∘ Equiv.swap 1 3) ∧
      sideForm S v 3 (siteMean S (L.below F)) < 0

namespace IsNumbering

variable {u : Node ι} {v : Fin 4 → ι}

/-- A numbering runs through the vertices. -/
theorem image_eq (h : IsNumbering S L u v) : Finset.univ.image v = L.verts u := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · exact h.1
  · rcases h.1 with rfl | rfl
    · rfl
    · rw [← Finset.image_image, Finset.image_univ_equiv]
      rfl

/-- A numbering names each vertex once. -/
theorem injective (hL : IsLayout S L) (hu : L.IsTet S u) (h : IsNumbering S L u v) :
    Injective v := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · exact fun a b e => (linearIndependent_of_coneDet_ne_zero h.2.ne').injective
      (congrArg S.site e)
  · have hinj := (hL.isFlip F hu.1 j hu.2).injective
    rcases h.1 with rfl | rfl
    · exact hinj
    · exact hinj.comp (Equiv.injective _)

/-- Numberings move along. -/
theorem smul (hE : L.IsEquivariant ρ) (hu : L.IsTet S u) (h : IsNumbering S L u v) (g : G) :
    IsNumbering S L (moveNode g u) (fun i => g • v i) := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · refine ⟨by rw [← h.1, Finset.image_image]; rfl, ?_⟩
    rw [show (S.site ∘ fun i => g • v i) = ρ.rep g ∘ (S.site ∘ v) from
      funext fun i => (ρ.rep_site g (v i)).symm, coneDet_map]
    exact mul_pos (hE.det_pos g) h.2
  · obtain ⟨h1, -, -, h4, -⟩ := hE.twoCell g F hu.1
    refine ⟨h.1.imp (fun e => funext fun i => ?_) (fun e => funext fun i => ?_), ?_⟩
    · rw [e]
      exact (h4 j i).symm
    · rw [e, comp_apply, comp_apply]
      exact (h4 j _).symm
    · rw [h1, siteMean_image ρ, sideForm_smul]
      exact mul_neg_of_pos_of_neg (hE.det_pos g) h.2

end IsNumbering

namespace IsLayout

variable (hL : IsLayout S L) {F t : Finset ι}

include hL

/-- A form vanishing on a triangle of a two-dimensional cell is a multiple of the form of the
cell. -/
theorem mul_form_eq (hF : IsTwoCell S F) (htF : t ⊆ F) (hi : LinearIndepOn ℝ S.site (t : Set ι))
    (ht : t.card = 3) (D : Space →ₗ[ℝ] ℝ) (hD : ∀ a ∈ t, D (S.site a) = 0) (x y : Space) :
    D x * L.form S F y = D y * L.form S F x := by
  obtain ⟨-, -, -, hker, hrank⟩ := hL.twoCell_spec hF
  have hspan : Submodule.span ℝ (S.site '' t) = Submodule.span ℝ (S.site '' F) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono
      (image_mono (Finset.coe_subset.2 htF))) (le_of_eq ?_)
    have h := finrank_span_eq_card hi.linearIndependent
    rw [← Set.image_eq_range S.site (t : Set ι)] at h
    rw [hrank, h]
    simp [ht]
  have hle : Submodule.span ℝ (S.site '' t) ≤ LinearMap.ker D := Submodule.span_le.2 (by
    rintro _ ⟨a, ha, rfl⟩
    exact hD a ha)
  have hmem : L.form S F y • x - L.form S F x • y ∈ LinearMap.ker D := hle (by
    rw [hspan, hker, LinearMap.mem_ker]
    show L.form S F (L.form S F y • x - L.form S F x • y) = 0
    simp [mul_comm])
  rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero]
    at hmem
  linarith

/-- Exposed triangles lie in the cell and are independent. -/
theorem stage_spec (hF : IsTwoCell S F) {k : ℕ} (hk : k ≤ L.len F) (ht : t ∈ L.stage F k) :
    t ⊆ F ∧ LinearIndepOn ℝ S.site (t : Set ι) ∧ t.card = 3 :=
  ⟨(hL.isTriangulation F hF k hk).subset t ht, (hL.isTriangulation F hF k hk).indep t ht,
    hL.card_of_mem_stage hF hk ht⟩

/-- The vertices of a flip at the cell below: their form is not zero. -/
theorem sideForm_flip_ne (hF : IsTwoCell S F) {j : ℕ} (hj : j < L.len F) :
    sideForm S (L.flip F j) 3 (siteMean S (L.below F)) ≠ 0 := by
  set q := L.flip F j
  have hf := hL.isFlip F hF j hj
  have hmem : ({q 0, q 1, q 2} : Finset ι) ∈ L.stage F j := hf.old_subset (by simp [oldPair, q])
  obtain ⟨htF, hi, h3⟩ := hL.stage_spec hF hj.le hmem
  intro h
  have hmul := hL.mul_form_eq hF htF hi h3 (sideForm S q 3) (fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [sideForm_site]) (L.dir S F)
    (siteMean S (L.below F))
  rw [h, zero_mul] at hmul
  refine (hL.isFlipSequence hF).det_ne j hj ?_
  have hd : sideForm S q 3 (L.dir S F) = 0 :=
    (mul_eq_zero.1 hmul).resolve_right (hL.dir_spec hF).1.ne'
  rw [← hd, sideForm_apply]
  refine congrArg frameBasis.det (funext fun i => ?_)
  fin_cases i <;> simp [q]

/-- The fourth vertex of a flip makes the forms of its sides proportional, with signs. -/
theorem exists_sideForm_flip (hF : IsTwoCell S F) {j : ℕ} (hj : j < L.len F) :
    ∃ k : Fin 4 → ℝ, k 0 < 0 ∧ 0 < k 1 ∧ k 2 < 0 ∧ k 3 = 1 ∧
      ∀ i x, sideForm S (L.flip F j) i x = k i * sideForm S (L.flip F j) 3 x := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h⟩ := (hL.isFlip F hF j hj).ratio
  refine ⟨![-α, β, -γ, 1], by simpa, by simpa, by simpa, rfl, fun i x => ?_⟩
  have hr : S.site (L.flip F j 3) =
      ∑ i, (![α, -β, γ, 0] : Fin 4 → ℝ) i • S.site (L.flip F j i) := by
    simp [Fin.sum_univ_four, h, sub_eq_add_neg]
  fin_cases i
  · simpa using sideForm_combination (L.flip F j) (a := 0) (b := 3) (by decide) rfl hr x
  · simpa using sideForm_combination (L.flip F j) (a := 1) (b := 3) (by decide) rfl hr x
  · simpa using sideForm_combination (L.flip F j) (a := 2) (b := 3) (by decide) rfl hr x
  · simp

/-- On a flat tetrahedron the old sides face the cell below and the new ones the cell above. -/
theorem sideForm_flat {j : ℕ} (hF : IsTwoCell S F) (hj : j < L.len F) {v : Fin 4 → ι}
    (hv : IsNumbering S L (Sum.inr (F, j)) v) {a : Fin 4} (ha : v a ∉ t) :
    (t ∈ oldPair (L.flip F j) → sideForm S v a (siteMean S (L.below F)) < 0) ∧
      (t ∈ newPair (L.flip F j) → 0 < sideForm S v a (siteMean S (L.below F))) := by
  set q := L.flip F j
  set m := siteMean S (L.below F)
  obtain ⟨k, h0, h1, h2, h3, hk⟩ := hL.exists_sideForm_flip hF hj
  obtain ⟨π, rfl, hπ3⟩ : ∃ π : Equiv.Perm (Fin 4), v = q ∘ π ∧ 0 < k (π 3) := by
    rcases hv.1 with rfl | rfl
    · exact ⟨Equiv.refl _, rfl, h3 ▸ one_pos⟩
    · exact ⟨Equiv.swap 1 3, rfl, by simpa using h1⟩
  have hc : ∀ b, sideForm S (q ∘ π) b m =
      k (π b) * ((Equiv.Perm.sign π : ℤ) * sideForm S q 3 m) := fun b => by
    rw [sideForm_comp, hk]
    ring
  have hneg : ((Equiv.Perm.sign π : ℤ) : ℝ) * sideForm S q 3 m < 0 := by
    have := hv.2
    rw [hc] at this
    exact (mul_neg_iff.1 this).elim (fun h => h.2) fun h => absurd h.1 hπ3.not_gt
  rw [hc]
  rw [comp_apply] at ha
  generalize π a = i at ha
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · refine mul_neg_of_pos_of_neg ?_ hneg
    simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> fin_cases i <;> simp_all
  · refine mul_pos_of_neg_of_neg ?_ hneg
    simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> fin_cases i <;> simp_all

/-- On a simplex the side on a two-dimensional cell faces away from the apex. -/
theorem sideForm_solid {A s : Finset ι} (hF : IsTwoCell S F) (hA : IsCellSet S A)
    (hs : s ∈ L.tri A) (htF : t ⊆ F) (hts : t ⊆ s) (ht : t.card = 3) {v : Fin 4 → ι}
    (hv : IsNumbering S L (Sum.inl (A, s)) v) {a : Fin 4} (ha : v a ∉ t) :
    (A = L.below F → 0 < sideForm S v a (siteMean S (L.below F))) ∧
      (A = L.above F → sideForm S v a (siteMean S (L.below F)) < 0) := by
  obtain ⟨h1, h2, -, -⟩ := hL.cells F hF
  have hT := hL.tri_isTriangulation A hA
  have hzero : ∀ b ∈ t, sideForm S v a (S.site b) = 0 := fun b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hv.1.symm ▸ hts hb : b ∈ Finset.univ.image v)
    rw [sideForm_site, if_neg fun e : i = a => ha (e ▸ hb)]
  have hva : v a ∈ A := hT.subset s hs (hv.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ a))
  have hm : 0 < L.form S F (siteMean S (L.below F)) := (hL.dir_spec hF).1
  have hmul := hL.mul_form_eq hF htF ((hT.indep s hs).mono (Finset.coe_subset.2 hts)) ht _ hzero
    (siteMean S (L.below F)) (S.site (v a))
  rw [sideForm_site, if_pos rfl] at hmul
  have hrhs := mul_pos hv.2 hm
  rw [← hmul] at hrhs
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
  · exact pos_of_mul_pos_left hrhs (h1.facetForm_nonneg h2 hva).1
  · have hle : L.form S F (S.site (v a)) ≤ 0 := by
      have := (h2.facetForm_nonneg h1 hva).1
      rw [facetForm_swap, neg_nonneg] at this
      exact this
    exact neg_of_mul_pos_left hrhs hle

/-- A carrier faces up. -/
theorem sideForm_carrier (hF : IsTwoCell S F) {k : ℕ} (hk : k ≤ L.len F) (ht : t ∈ L.stage F k)
    {u : Node ι} (hc : L.IsCarrier F k t u) {v : Fin 4 → ι} (hv : IsNumbering S L u v)
    {a : Fin 4} (ha : v a ∉ t) : 0 < sideForm S v a (siteMean S (L.below F)) := by
  obtain ⟨htF, -, h3⟩ := hL.stage_spec hF hk ht
  rw [Layout.IsCarrier.eq_def] at hc
  cases ho : owner (L.flip F) k t with
  | none =>
    rw [ho] at hc
    obtain ⟨s, hs, hts, rfl⟩ := hc
    exact (hL.sideForm_solid hF (hL.cells F hF).1 hs htF hts h3 hv ha).1 rfl
  | some j =>
    rw [ho] at hc
    obtain rfl := hc
    exact (hL.sideForm_flat hF (by have := (owner_lt ho).1; omega) hv ha).2 (owner_lt ho).2

/-- **Gluings are odd.** -/
theorem sign_eq_neg_one {u u' : Node ι} (hm : L.Mate S u u' t) {v v' : Fin 4 → ι}
    (hv : IsNumbering S L u v) (hv' : IsNumbering S L u' v') {a : Fin 4} (ha : v a ∉ t)
    {π : Equiv.Perm (Fin 4)} (ha' : v' (π a) ∉ t) (hπ : ∀ b, b ≠ a → v' (π b) = v b) :
    Equiv.Perm.sign π = -1 := by
  wlog hg : L.Glued S u u' t generalizing u u' v v' a π
  · rw [← Equiv.Perm.sign_inv π]
    refine this hm.symm hv' hv ha' (π := π⁻¹) (by simpa using ha) (fun b hb => ?_)
      (hm.resolve_left hg)
    have := hπ (π⁻¹ b) fun e => hb (by rw [← e]; simp)
    simpa using this.symm
  have hD : ∀ x, sideForm S v a x = (Equiv.Perm.sign π : ℤ) * sideForm S v' (π a) x := fun x => by
    rw [← sideForm_comp, sideForm_apply, sideForm_apply]
    congr 1
    funext b
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [update_of_ne hb, hπ b hb]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  swap
  · exact hs
  exfalso
  simp only [hs, Units.val_one, Int.cast_one, one_mul] at hD
  cases hg with
  | @inner A s s' _ hA hs₁ hs₂ hne hi h3 =>
    have hT := hL.tri_isTriangulation A hA
    have hins : ∀ {s : Finset ι} {v : Fin 4 → ι} {a : Fin 4}, Finset.univ.image v = s →
        s.card = 4 → t ⊆ s → v a ∉ t → insert (v a) t = s := fun hv h4 hts hat =>
      Finset.eq_of_subset_of_card_le (Finset.insert_subset
        (hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) hts)
        (by rw [h4, Finset.card_insert_of_notMem hat, h3])
    have e₁ := hins hv.1 (hL.card_of_mem_tri hA hs₁) (hi ▸ Finset.inter_subset_left) ha
    have e₂ := hins hv'.1 (hL.card_of_mem_tri hA hs₂) (hi ▸ Finset.inter_subset_right) ha'
    have hzero : ∀ b ∈ t, sideForm S v a (S.site b) = 0 := fun b hb => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1
        (hv.1.symm ▸ e₁ ▸ Finset.mem_insert_of_mem hb : b ∈ Finset.univ.image v)
      rw [sideForm_site, if_neg fun e : i = a => ha (e ▸ hb)]
    have hpos : 0 < sideForm S v a (S.site (v a)) := by
      rw [sideForm_site, if_pos rfl]
      exact hv.2
    have hpos' : 0 < sideForm S v a (S.site (v' (π a))) := by
      rw [hD, sideForm_site, if_pos rfl]
      exact hv'.2
    refine hne (e₁.symm.trans ?_)
    rw [hT.eq_of_same_side ha ha' (e₁.symm ▸ hs₁) (e₂.symm ▸ hs₂) hzero hpos hpos', e₂]
  | @lay F _ k _ hF hk ht hu =>
    have h1 := hL.sideForm_carrier hF hk.le ((hL.isFlip F hF k hk).old_subset ht) hu hv ha
    have h2 := (hL.sideForm_flat hF hk hv' ha').1 ht
    rw [hD] at h1
    linarith
  | @cap F _ s _ hF ht hu hs₁ hts =>
    have h1 := hL.sideForm_carrier hF le_rfl ht hu hv ha
    obtain ⟨htF, -, h3⟩ := hL.stage_spec hF le_rfl ht
    have h2 := (hL.sideForm_solid hF (hL.cells F hF).2.1 hs₁ htF hts h3 hv' ha').2 rfl
    rw [hD] at h1
    linarith

/-- Every tetrahedron has a numbering. -/
theorem exists_isNumbering {u : Node ι} (hu : L.IsTet S u) : ∃ v, IsNumbering S L u v := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · obtain ⟨hA, hs⟩ := hu
    set e : Fin 4 ≃ s := (s.equivFinOfCardEq (hL.card_of_mem_tri hA hs)).symm
    have hli : LinearIndependent ℝ (S.site ∘ fun i => (e i : ι)) :=
      ((hL.tri_isTriangulation A hA).indep s hs).linearIndependent.comp e e.injective
    obtain ⟨π, hπ⟩ := exists_coneDet_pos hli
    refine ⟨fun i => (e (π i) : ι), ?_, hπ⟩
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e _).2, fun hb => ⟨π.symm (e.symm ⟨b, hb⟩), by simp⟩⟩
  · obtain ⟨hF, hj⟩ := hu
    obtain ⟨k, -, h1, -, -, hk⟩ := hL.exists_sideForm_flip hF hj
    rcases (hL.sideForm_flip_ne hF hj).lt_or_gt with h | h
    · exact ⟨_, .inl rfl, h⟩
    · refine ⟨_, .inr rfl, ?_⟩
      rw [sideForm_comp, Equiv.Perm.sign_swap (by decide), Equiv.swap_apply_right, hk]
      simpa using mul_pos h1 h

end IsLayout

/-- Representatives of the tetrahedra of a layout up to the group, with numbered vertices, and the
pairing of their sides. -/
structure Layout.OrbitData (L : Layout ι) {S : Sites ι} (ρ : S.Action G) where
  /-- The representatives. -/
  Tet : Type
  /-- The pairs of glued sides. -/
  Face : Type
  [fintypeTet : Fintype Tet]
  [fintypeFace : Fintype Face]
  /-- The two sides of a face. -/
  side : Face × Bool ≃ Tet × Fin 4
  /-- The gluing of a face. -/
  perm : Face → Equiv.Perm (Fin 4)
  perm_apex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2
  sign_perm : ∀ f, Equiv.Perm.sign (perm f) = -1
  /-- The element that moves the second tetrahedron of a face next to the first. -/
  deck : Face → G
  /-- The tetrahedron of a representative. -/
  node : Tet → Node ι
  /-- The numbered vertices. -/
  vertex : Tet → Fin 4 → ι
  isTet : ∀ t, L.IsTet S (node t)
  existsUnique_moveNode : ∀ u, L.IsTet S u → ∃! p : G × Tet, moveNode p.1 (node p.2) = u
  isNumbering : ∀ t, IsNumbering S L (node t) (vertex t)
  vertex_glue : ∀ f b, b ≠ (side (f, false)).2 →
    deck f • vertex (side (f, true)).1 (perm f b) = vertex (side (f, false)).1 b
  mate : ∀ f, L.Mate S (node (side (f, false)).1) (moveNode (deck f) (node (side (f, true)).1))
    ((Finset.univ.erase (side (f, false)).2).image (vertex (side (f, false)).1))

instance {L : Layout ι} {S : Sites ι} {ρ : S.Action G} (O : L.OrbitData ρ) : Fintype O.Tet :=
  O.fintypeTet

instance {L : Layout ι} {S : Sites ι} {ρ : S.Action G} (O : L.OrbitData ρ) : Fintype O.Face :=
  O.fintypeFace

namespace Layout.IsEquivariant

variable (hE : L.IsEquivariant ρ) (hL : IsLayout S L)

include hE hL

/-- Only the identity fixes a tetrahedron. -/
theorem eq_one_of_moveNode_eq {u : Node ι} (hu : L.IsTet S u) {g : G} (h : moveNode g u = u) :
    g = 1 := by
  obtain ⟨v, hv⟩ := hL.exists_isNumbering hu
  have hcard : (L.verts u).card = 4 := by
    rw [← hv.image_eq, Finset.card_image_of_injective _ (hv.injective hL hu), Finset.card_univ,
      Fintype.card_fin]
  refine ρ.eq_one_of_smul_eq (A := L.verts u) (by omega) ?_
  rw [Finset.smul_finset_def, ← (hE.isTet hu g).2, h]

/-- **There are finitely many tetrahedra up to the group.** -/
theorem exists_orbit_representatives : ∃ (n : ℕ) (node : Fin n → Node ι),
    (∀ t, L.IsTet S (node t)) ∧
      ∀ u, L.IsTet S u → ∃! p : G × Fin n, moveNode p.1 (node p.2) = u := by
  classical
  obtain ⟨F₀, hF₀⟩ := exists_finset_forall_vertex ρ
  have hcell : ∀ A, IsCellSet S A → ∃ g : G, A.image (g • ·) ⊆ F₀ := fun A hA => by
    obtain ⟨hv, hc⟩ := hA.centre_spec
    obtain ⟨g, hg⟩ := hF₀ _ hv
    refine ⟨g, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact hg (smul_mem_smul_set (hc.symm ▸ hb))
  let N : Finset (Node ι) := ((F₀.powerset ×ˢ F₀.powerset).image Sum.inl ∪
    F₀.powerset.biUnion fun F => (Finset.range (L.len F)).image fun j => Sum.inr (F, j)).filter
      (L.IsTet S)
  have hcover : ∀ u, L.IsTet S u → ∃ g : G, moveNode g u ∈ N := by
    intro u hu
    rcases u with ⟨A, s⟩ | ⟨F, j⟩
    · obtain ⟨g, hg⟩ := hcell A hu.1
      refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_union_left _ ?_, (hE.isTet hu g).1⟩⟩
      refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨Finset.mem_powerset.2 hg,
        Finset.mem_powerset.2 ?_⟩, rfl⟩
      exact (Finset.image_subset_image ((hL.tri_isTriangulation A hu.1).subset s hu.2)).trans hg
    · obtain ⟨hFb, -, -, -, -⟩ := hL.twoCell_spec hu.1
      obtain ⟨g, hg⟩ := hcell _ (hL.cells F hu.1).1
      refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_union_right _ ?_, (hE.isTet hu g).1⟩⟩
      refine Finset.mem_biUnion.2 ⟨_, Finset.mem_powerset.2
        ((Finset.image_subset_image hFb).trans hg), Finset.mem_image.2 ⟨j, ?_, rfl⟩⟩
      exact Finset.mem_range.2 ((hE.twoCell g F hu.1).2.2.1 ▸ hu.2)
  let r : Setoid N :=
    { r := fun x y => ∃ g : G, moveNode g x.1 = y.1
      iseqv := ⟨fun x => ⟨1, moveNode_one _⟩,
        fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, ← moveNode_mul, inv_mul_cancel, moveNode_one]⟩,
        fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [moveNode_mul, h, h']⟩⟩ }
  let e := Fintype.equivFin (Quotient r)
  refine ⟨_, fun t => ((e.symm t).out).1, fun t => (Finset.mem_filter.1 ((e.symm t).out).2).2,
    fun u hu => ?_⟩
  obtain ⟨g, hg⟩ := hcover u hu
  set x : N := ⟨_, hg⟩
  obtain ⟨g', hg'⟩ : ∃ g' : G, moveNode g' (Quotient.mk r x).out.1 = x.1 :=
    Quotient.exact (Quotient.out_eq (Quotient.mk r x))
  have hu' : moveNode (g⁻¹ * g') (Quotient.mk r x).out.1 = u := by
    rw [moveNode_mul, hg', ← moveNode_mul, inv_mul_cancel, moveNode_one]
  refine ⟨(g⁻¹ * g', e (Quotient.mk r x)), by simp [hu'], ?_⟩
  rintro ⟨γ, t⟩ (hγ : moveNode γ ((e.symm t).out).1 = u)
  have ht : t = e (Quotient.mk r x) := by
    refine e.symm_apply_eq.1 ((Quotient.out_eq (e.symm t)).symm.trans ?_)
    exact Quotient.sound ⟨g * γ, by rw [moveNode_mul, hγ]⟩
  subst ht
  rw [Equiv.symm_apply_apply] at hγ
  refine Prod.ext ?_ rfl
  refine (inv_mul_eq_one.1 (hE.eq_one_of_moveNode_eq hL
    (Finset.mem_filter.1 (Quotient.mk r x).out.2).2 ?_)).symm
  rw [moveNode_mul, hγ, ← hu', ← moveNode_mul, inv_mul_cancel, moveNode_one]

/-- **Numbered representatives are glued.** The sides of given representatives with given
numberings are paired by the gluings of the layout. -/
theorem exists_orbitData {τ : Type} [Fintype τ] (node : τ → Node ι)
    (hnode : ∀ t, L.IsTet S (node t))
    (huniq : ∀ u, L.IsTet S u → ∃! p : G × τ, moveNode p.1 (node p.2) = u)
    (v : τ → Fin 4 → ι) (hv : ∀ t, IsNumbering S L (node t) (v t)) :
    ∃ (O : L.OrbitData ρ) (e : τ ≃ O.Tet), ∀ t, O.node (e t) = node t ∧ O.vertex (e t) = v t := by
  classical
  have hinj : ∀ t, Injective (v t) := fun t => (hv t).injective hL (hnode t)
  -- the triangle of a side
  let tri : τ × Fin 4 → Finset ι := fun p => (Finset.univ.erase p.2).image (v p.1)
  have htri3 : ∀ p, (tri p).card = 3 := fun p => by
    simp [tri, Finset.card_image_of_injective _ (hinj p.1)]
  have htrisub : ∀ p, tri p ⊆ L.verts (node p.1) := fun p =>
    (hv p.1).image_eq ▸ Finset.image_subset_image (Finset.subset_univ _)
  have hmem : ∀ p b, v p.1 b ∈ tri p ↔ b ≠ p.2 := fun p b => by
    simp [tri, (hinj p.1).eq_iff]
  -- two sides are paired by an element and a gluing
  let Pair : τ × Fin 4 → τ × Fin 4 → G → Equiv.Perm (Fin 4) → Prop := fun p q g π =>
    π p.2 = q.2 ∧ (∀ b, b ≠ p.2 → g • v q.1 (π b) = v p.1 b) ∧
      L.Mate S (node p.1) (moveNode g (node q.1)) (tri p)
  have himage : ∀ {p q g π}, Pair p q g π → (tri q).image (g • ·) = tri p := by
    rintro p q g π ⟨ha, hb, -⟩
    have : Finset.univ.erase q.2 = (Finset.univ.erase p.2).image π := by
      rw [Finset.image_erase π.injective, Finset.image_univ_equiv, ha]
    simp only [tri, this, Finset.image_image]
    exact Finset.image_congr fun b hb' => hb b (Finset.ne_of_mem_erase hb')
  have hex : ∀ p, ∃ q g π, Pair p q g π := by
    intro p
    obtain ⟨u', hm, -⟩ := hL.existsUnique_mate (hnode p.1) (htrisub p) (htri3 p)
    have hspec : (L.IsTet S u' ∧ tri p ⊆ L.verts u') := by
      rcases hm with h | h
      exacts [⟨(hL.glued_spec h).1.2.1, (hL.glued_spec h).2.2.1⟩,
        ⟨(hL.glued_spec h).1.1, (hL.glued_spec h).2.1⟩]
    obtain ⟨⟨g, j⟩, hj, -⟩ := huniq u' hspec.1
    subst hj
    have hvg := (hv j).smul hE (hnode j) g
    set w := fun i => g • v j i
    have hw : Injective w := (MulAction.injective g).comp (hinj j)
    obtain ⟨a', ha'⟩ : ∃ a', w a' ∉ tri p := by
      by_contra! h
      have := Finset.card_le_card (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact h i : Finset.univ.image w ⊆ tri p)
      rw [Finset.card_image_of_injective _ hw, htri3, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hidx : ∀ b, ∃ c, if b = p.2 then c = a' else w c = v p.1 b := fun b => by
      split_ifs with hb
      · exact ⟨a', rfl⟩
      · obtain ⟨c, -, hc⟩ := Finset.mem_image.1
          (hvg.image_eq.symm ▸ hspec.2 ((hmem p b).2 hb) : v p.1 b ∈ Finset.univ.image w)
        exact ⟨c, hc⟩
    choose f hf using hidx
    have hfinj : Injective f := fun b b' e => by
      by_contra hne
      have hb := hf b
      have hb' := hf b'
      split_ifs at hb hb' with h h'
      · exact hne (h.trans h'.symm)
      · exact ha' (by rw [← hb, e, hb']; exact (hmem p b').2 h')
      · exact ha' (by rw [← hb', ← e, hb]; exact (hmem p b).2 h)
      · exact hne (hinj _ (by rw [← hb, ← hb', e]))
    refine ⟨(j, a'), g, Equiv.ofBijective f hfinj.bijective_of_finite, ?_, fun b hb => ?_, hm⟩
    · simpa using hf p.2
    · simpa [hb] using hf b
  have hone : ∀ {p q q' g g' π π'}, Pair p q g π → Pair p q' g' π' → q = q' ∧ g = g' := by
    rintro p ⟨j, a'⟩ ⟨j', a''⟩ g g' π π' h h'
    have hu := (hL.existsUnique_mate (hnode p.1) (htrisub p) (htri3 p)).unique h.2.2 h'.2.2
    have htet : L.IsTet S (moveNode g (node j)) := (hE.isTet (hnode j) g).1
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
      ((huniq _ htet).unique (y₁ := (g, j)) (y₂ := (g', j')) rfl hu.symm)
    refine ⟨Prod.ext rfl ?_, rfl⟩
    have e := Finset.image_injective (MulAction.injective g) ((himage h).trans (himage h').symm)
    by_contra hne
    exact (hmem (j, a') a').1 (e ▸ (hmem (j, a'') a').2 hne) rfl
  have hsign : ∀ {p q g π}, Pair p q g π → Equiv.Perm.sign π = -1 := by
    rintro p q g π h
    refine hL.sign_eq_neg_one h.2.2 (hv p.1) ((hv q.1).smul hE (hnode q.1) g) (a := p.2)
      (fun h' => (hmem p p.2).1 h' rfl) ?_ h.2.1
    rw [← himage h, h.1]
    simp only [Finset.mem_image, not_exists, not_and]
    intro x hx e
    rw [MulAction.injective g e] at hx
    exact (hmem q q.2).1 hx rfl
  have hsymm : ∀ {p q g π}, Pair p q g π → Pair q p g⁻¹ π⁻¹ := by
    rintro p q g π h
    obtain ⟨ha, hb, hm⟩ := h
    refine ⟨by rw [← ha]; simp, fun b hb' => ?_, ?_⟩
    · have := hb (π⁻¹ b) fun e => hb' (by rw [← ha, ← e]; simp)
      rw [← this]
      simp
    · have := (hE.mate hL hm.symm g⁻¹)
      rw [← moveNode_mul, inv_mul_cancel, moveNode_one, ← himage ⟨ha, hb, hm⟩,
        Finset.image_image] at this
      simpa [Function.comp_def] using this
  choose σ deck perm hσ using hex
  have hinv : ∀ p, σ (σ p) = p := fun p => ((hone (hsymm (hσ p)) (hσ (σ p))).1).symm
  have hfix : ∀ p, σ p ≠ p := by
    intro p e
    obtain ⟨ha, hb, hm⟩ := hσ p
    rw [e] at ha hb
    have h1 : deck p = 1 := by
      have := himage (hσ p)
      rw [e] at this
      exact ρ.eq_one_of_smul_eq (A := tri p) (by rw [htri3]; omega)
        (by rw [Finset.smul_finset_def]; exact this)
    have : perm p = 1 := Equiv.ext fun b => by
      rcases eq_or_ne b p.2 with rfl | hb'
      · exact ha
      · exact hinj p.1 (by simpa [h1] using hb b hb')
    have := hsign (hσ p)
    simp_all
  let ord := Fintype.equivFin (τ × Fin 4)
  let side : {p // ord p < ord (σ p)} × Bool → τ × Fin 4 :=
    fun x => if x.2 then σ x.1.1 else x.1.1
  have hside : Bijective side := by
    refine ⟨?_, fun p => ?_⟩
    · rintro ⟨⟨p, hp⟩, bp⟩ ⟨⟨q, hq⟩, bq⟩ e
      cases bp <;> cases bq <;> simp only [side, if_true, if_false, Bool.false_eq_true] at e
      · subst e
        rfl
      · subst e
        rw [hinv] at hp
        exact absurd hq hp.not_gt
      · subst e
        rw [hinv] at hq
        exact absurd hp hq.not_gt
      · obtain rfl : p = q := by rw [← hinv p, e, hinv]
        rfl
    · rcases lt_trichotomy (ord p) (ord (σ p)) with h | h | h
      · exact ⟨(⟨p, h⟩, false), rfl⟩
      · exact absurd (ord.injective h).symm (hfix p)
      · exact ⟨(⟨σ p, by rwa [hinv]⟩, true), by simp [side, hinv]⟩
  exact ⟨{
    Tet := τ
    Face := {p // ord p < ord (σ p)}
    side := Equiv.ofBijective side hside
    perm := fun f => perm f.1
    deck := fun f => deck f.1
    node := node
    vertex := v
    perm_apex := fun f => (hσ f.1).1
    sign_perm := fun f => hsign (hσ f.1)
    isTet := hnode
    existsUnique_moveNode := huniq
    isNumbering := hv
    vertex_glue := fun f b hb => (hσ f.1).2.1 b hb
    mate := fun f => (hσ f.1).2.2 }, Equiv.refl τ, fun _ => ⟨rfl, rfl⟩⟩

/-- **An equivariant layout has glued representatives.** -/
theorem nonempty_orbitData : Nonempty (L.OrbitData ρ) := by
  obtain ⟨n, node, hnode, huniq⟩ := hE.exists_orbit_representatives hL
  choose v hv using fun t => hL.exists_isNumbering (hnode t)
  exact ⟨(hE.exists_orbitData hL node hnode huniq v hv).choose⟩

end Layout.IsEquivariant

end SpineCalculus.Filling

end
