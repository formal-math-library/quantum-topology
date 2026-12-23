import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Weight
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.ColourMonoid
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Decomposition

/-!
# Standard colours of a band graph

The colours of a band graph, sorted by the isotopy classes of their curves, have standard members:
in each class the least for the lexicographic order after the number of strands. One colour model
over a field in which `A² + A⁻² ≠ 0` shows that they make a shape, and every colour model over any
field then has data of this shape whose basis consists of the skeins of the standard colours, each
a unit multiple of a simple diagram whose components have standard colours that add up to it.

## Main definitions

* `Canon.Skein.BandModel.colourClasses`, `Canon.Skein.BandModel.colourShape`
* `Canon.Skein.BandModel.colourData`

## Main results

* `Canon.Skein.BandModel.colourData_basis`
* `Canon.Skein.BandModel.exists_colourData_basis_eq_smul`
-/

noncomputable section

open Canon.ChordCalculus Canon.StandardFaces
open scoped Manifold ContDiff
open Finsupp (single toMultiset)

namespace Canon.ChordCalculus.Rules

/-- A product of skeins of colours lies in the span of those of the colours up to their sum. -/
lemma prod_colourVal_mem_span {β : Type*} [Fintype β] {R K : Type*} [CommRing R] [Ring K]
    [Algebra R K] (C : Rules β R K) (L : List (β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ))
    (hL : ∀ c ∈ L, c ∈ colours C.pos_injective C.disc) :
    (L.map C.colourVal).prod ∈
      Submodule.span R (C.colourVal '' {c | c ∈ colours C.pos_injective C.disc ∧ c ≤ L.sum}) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, ← C.colourVal_zero]
    exact Submodule.subset_span ⟨0, ⟨zero_mem _, le_rfl⟩, rfl⟩
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.forall_mem_cons.1 hL
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    suffices h : Submodule.map (LinearMap.mulLeft R (C.colourVal x))
        (Submodule.span R (C.colourVal '' {c | c ∈ colours C.pos_injective C.disc ∧ c ≤ L.sum})) ≤
        Submodule.span R (C.colourVal '' {c | c ∈ colours C.pos_injective C.disc ∧ c ≤ x + L.sum})
      from h (Submodule.mem_map_of_mem (ih hL))
    rw [Submodule.map_span_le]
    rintro _ ⟨c, ⟨hc, hcle⟩, rfl⟩
    obtain ⟨v, hv⟩ := C.colourVal_mul hx hc
    have hle : x + c ≤ x + L.sum := by gcongr
    have h₁ : C.colourLower (x + c) ≤ Submodule.span R
        (C.colourVal '' {d | d ∈ colours C.pos_injective C.disc ∧ d ≤ x + L.sum}) :=
      Submodule.span_mono (Set.image_mono fun d hd => ⟨hd.1, hd.2.le.trans hle⟩)
    have h₂ : (v : R) • C.colourVal (x + c) ∈ Submodule.span R
        (C.colourVal '' {d | d ∈ colours C.pos_injective C.disc ∧ d ≤ x + L.sum}) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨add_mem hx hc, hle⟩, rfl⟩)
    simpa using Submodule.add_mem _ (h₁ hv) h₂

end Canon.ChordCalculus.Rules

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {o : ManifoldOrientation I F} {G : BandData F}

/-- The colours of a band graph with the classes of their curves and the number of strands. -/
def colourClasses (hG : IsBandGraph o G) :
    Classes (Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1))
      (Set.range (SimpleDiagram.exponent (I := I) (F := F))) where
  gens := (colours_fg hG.sidePos_injective G.sideDisc).choose.erase 0
  zero_notMem := Finset.notMem_erase _ _
  tot :=
    { toFun := fun c => ∑ b, c (.inl b)
      map_zero' := by simp
      map_add' := fun x y => by simp [Finset.sum_add_distrib] }
  cls c := ⟨colourExponent hG c, colourExponent_mem_range hG c⟩

/-- The monoid of these classes consists of the colours. -/
lemma colourClasses_monoid (hG : IsBandGraph o G) :
    (colourClasses hG).monoid = colours hG.sidePos_injective G.sideDisc := by
  classical
  refine le_antisymm (AddSubmonoid.closure_le.2 fun c hc => ?_) ?_
  · rw [← (colours_fg hG.sidePos_injective G.sideDisc).choose_spec]
    exact AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hc)
  · rw [← (colours_fg hG.sidePos_injective G.sideDisc).choose_spec, AddSubmonoid.closure_le]
    intro c hc
    rcases eq_or_ne c 0 with rfl | h
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (Finset.mem_erase.2 ⟨h, hc⟩)

namespace IsColourModel

variable {R : Type*} [CommRing R] {A : Rˣ} {C : Rules (Fin G.numEdges) R (SkeinAlgebra o R A)}

/-- The colours of the rules are those of the band graph. -/
lemma colours_eq (hC : IsColourModel o G R A C) (hG : IsBandGraph o G) :
    colours C.pos_injective C.disc = colours hG.sidePos_injective G.sideDisc := by
  have key : ∀ (p q : Fin G.numEdges × Bool → ℕ) (hp : Function.Injective p)
      (hq : Function.Injective q) (d d' : Fin G.numEdges × Bool → ℕ), p = q → d = d' →
      colours hp d = colours hq d' := by
    rintro p q hp hq d d' rfl rfl
    rfl
  exact key _ _ _ _ _ _ hC.pos_eq hC.disc_eq

end IsColourModel

variable {hG : IsBandGraph o G} (hE : Module.finrank ℝ E = 2) {k₀ : Type*} [Field k₀] {a₀ : k₀ˣ}
  {C₀ : Rules (Fin G.numEdges) k₀ (SkeinAlgebra o k₀ a₀)} (hC₀ : IsColourModel o G k₀ a₀ C₀)
  (ha₀ : (a₀ : k₀) ^ 2 + (↑a₀⁻¹ : k₀) ^ 2 ≠ 0)
include hE hC₀ ha₀

/-- The curves of a standard colour bound no discs. -/
theorem not_boundsDisc_of_mem_standard (D : G.Decomposition I)
    (hD : D.colour ∈ (colourClasses hG).standard) (i : Fin D.numParts) :
    ¬(D.curve i).BoundsDisc := by
  classical
  intro hi
  set e := fun j => ((Fintype.equivFin {j // ¬(D.curve j).BoundsDisc}).symm j).1
  set D' := D.restrict e (Subtype.val_injective.comp (Equiv.injective _))
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Fin D.numParts → M),
      ∑ j, f (e j) = ∑ j ∈ Finset.univ.filter (fun j => ¬(D.curve j).BoundsDisc), f j :=
    fun f => by
      rw [(Fintype.equivFin {j // ¬(D.curve j).BoundsDisc}).symm.sum_comp (fun j => f j.1)]
      exact (Finset.sum_subtype _ (fun j => by simp) f).symm
  have hlt : D'.colour < D.colour := by
    have h : D.colour = D'.colour + ∑ j ∈ Finset.univ.filter (fun j => (D.curve j).BoundsDisc),
        ChordCalculus.colour G.sidePos (D.part j) := by
      show _ = ∑ j, ChordCalculus.colour G.sidePos (D.part (e j)) + _
      rw [hsum (fun j => ChordCalculus.colour G.sidePos (D.part j))]
      exact ((add_comm _ _).trans (Finset.sum_filter_add_sum_filter_not _ _ _)).symm
    refine h ▸ lt_of_le_of_ne le_self_add fun he => D.colour_part_ne_zero i (funext fun c => ?_)
    have hz := congrFun he c
    have hle := Finset.single_le_sum (s := Finset.univ.filter fun j => (D.curve j).BoundsDisc)
      (f := fun j => ChordCalculus.colour G.sidePos (D.part j) c) (fun _ _ => Nat.zero_le _)
      (a := i) (by simp [hi])
    simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at hz hle ⊢
    omega
  have hexp : D'.exponent = D.exponent := by
    rw [D'.exponent_eq_sum hG hE hC₀ ha₀, D.exponent_eq_sum hG hE hC₀ ha₀]
    show ∑ j, colourExponent hG (ChordCalculus.colour G.sidePos (D.part (e j))) = _
    rw [← (Fintype.equivFin {j // ¬(D.curve j).BoundsDisc}).sum_comp]
    simp only [e, Equiv.symm_apply_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => ¬(D.curve j).BoundsDisc)
      (fun j => by simp)
      (fun j => colourExponent hG (ChordCalculus.colour G.sidePos (D.part j)))]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [D.colourExponent_colour_part hG hE hC₀ ha₀, if_pos (by simpa using hj)]
  refine ((colourClasses hG).key_strictMono hlt).not_ge (hD.2 _ ?_ (Subtype.ext ?_))
  · rw [colourClasses_monoid]
    exact D'.colour_mem hG
  · show colourExponent hG _ = colourExponent hG _
    rw [D'.colourExponent_colour hG hE hC₀ ha₀, D.colourExponent_colour hG hE hC₀ ha₀, hexp]

variable {k : Type*} [Field k] {A : kˣ} {C : Rules (Fin G.numEdges) k (SkeinAlgebra o k A)}
  (hC : IsColourModel o G k A C)

/-- The skein of a colour is a multiple of the monomial of its class, a unit one if it is
standard. -/
theorem exists_colourVal_eq_smul_monomial (hG : IsBandGraph o G) (hC : IsColourModel o G k A C)
    {c : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ}
    (hc : c ∈ (colourClasses hG).monoid) :
    ∃ r : k, C.colourVal c = r • SkeinAlgebra.monomial o k A (colourExponent hG c) ∧
      (c ∈ (colourClasses hG).standard → r ≠ 0) := by
  rw [colourClasses_monoid] at hc
  obtain ⟨D, rfl⟩ := exists_decomposition_colour_eq (I := I) hG hc
  obtain ⟨u, hu⟩ := D.exists_colourVal_eq_smul hG hC hE
  refine ⟨_, by rw [D.colourExponent_colour hG hE hC₀ ha₀]; exact hu, fun hs => ?_⟩
  have : D.trivialCount = 0 := Finset.sum_eq_zero fun i _ => by
    classical
    exact if_neg (not_boundsDisc_of_mem_standard hE hC₀ ha₀ D hs i)
  simp [this]

/-- The monomials of the exponents of diagrams as a basis. -/
def monomialBasis (hG : IsBandGraph o G) (hC : IsColourModel o G k A C) :
    Module.Basis (Set.range (SimpleDiagram.exponent (I := I) (F := F))) k (SkeinAlgebra o k A) :=
  Module.Basis.mk (v := fun n => SkeinAlgebra.monomial o k A n.1)
    (SkeinAlgebra.linearIndepOn_monomial o k A hC.linearIndependent) (by
      refine top_le_iff.2 (top_le_iff.1 ((C.span_colourVal_eq_top (hC.val_eq ▸ hC.disc_eq ▸
        hC.span_eq_top)).symm.le.trans (Submodule.span_le.2 ?_)))
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨r, hr, -⟩ := exists_colourVal_eq_smul_monomial hE hC₀ ha₀ hG hC (c := c)
        (by rwa [colourClasses_monoid, ← hC.colours_eq hG])
      rw [hr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨_, colourExponent_mem_range hG c⟩, rfl⟩))

/-- A member of the monomial basis. -/
lemma monomialBasis_apply (hG : IsBandGraph o G) (hC : IsColourModel o G k A C)
    (n : Set.range (SimpleDiagram.exponent (I := I) (F := F))) :
    monomialBasis hE hC₀ ha₀ hG hC n = SkeinAlgebra.monomial o k A n.1 :=
  Module.Basis.mk_apply _ _ _

/-- Every exponent of a diagram is the class of a colour. -/
theorem exists_cls_eq (hG : IsBandGraph o G) (hC : IsColourModel o G k A C)
    (n : Set.range (SimpleDiagram.exponent (I := I) (F := F))) :
    ∃ c ∈ (colourClasses hG).monoid, (colourClasses hG).cls c = n := by
  by_contra hno
  push Not at hno
  have hx : monomialBasis hE hC₀ ha₀ hG hC n ∈
      Submodule.span k (C.colourVal '' (colours C.pos_injective C.disc : Set _)) :=
    (C.span_colourVal_eq_top (hC.val_eq ▸ hC.disc_eq ▸ hC.span_eq_top)).symm ▸ Submodule.mem_top
  refine (monomialBasis hE hC₀ ha₀ hG hC).linearIndependent.notMem_span_image
    (s := {m | m ≠ n}) (fun h => h rfl) (Submodule.span_le.2 ?_ hx)
  rintro _ ⟨c, hc, rfl⟩
  have hc' : c ∈ (colourClasses hG).monoid := by
    rwa [colourClasses_monoid, ← hC.colours_eq hG]
  obtain ⟨r, hr, -⟩ := exists_colourVal_eq_smul_monomial hE hC₀ ha₀ hG hC hc'
  rw [SetLike.mem_coe, hr]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(colourClasses hG).cls c, hno c hc', monomialBasis_apply hE hC₀ ha₀ hG hC _⟩)

open Classical in
/-- The skeins of the colours realise the classes. -/
def realization (hG : IsBandGraph o G) (hC : IsColourModel o G k A C) :
    (colourClasses hG).Realization k (SkeinAlgebra o k A) where
  D := C.colourVal
  D_zero := C.colourVal_zero
  basis := monomialBasis hE hC₀ ha₀ hG hC
  scalar c :=
    if h : c ∈ (colourClasses hG).monoid then
      (exists_colourVal_eq_smul_monomial hE hC₀ ha₀ hG hC h).choose
    else 1
  D_eq c hc := by
    rw [dif_pos hc, monomialBasis_apply]
    exact (exists_colourVal_eq_smul_monomial hE hC₀ ha₀ hG hC hc).choose_spec.1
  scalar_ne_zero c hc := by
    rw [dif_pos hc.1]
    exact (exists_colourVal_eq_smul_monomial hE hC₀ ha₀ hG hC hc.1).choose_spec.2 hc
  exists_cls_eq := exists_cls_eq hE hC₀ ha₀ hG hC
  twist s t :=
    if h : s ∈ colours C.pos_injective C.disc ∧ t ∈ colours C.pos_injective C.disc then
      ((C.colourVal_mul h.1 h.2).choose : k)
    else 1
  twist_ne_zero s t := by
    split_ifs with h
    · exact Units.ne_zero _
    · exact one_ne_zero
  mul_eq s hs t ht := by
    rw [colourClasses_monoid, ← hC.colours_eq hG] at hs ht
    rw [dif_pos ⟨hs, ht⟩, colourClasses_monoid, ← hC.colours_eq hG]
    exact (C.colourVal_mul hs ht).choose_spec

/-- Multiples of standard colours are standard. -/
theorem nsmul_mem_standard (hG : IsBandGraph o G) (n : ℕ)
    (s : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ)
    (hs : s ∈ (colourClasses hG).standard) : n • s ∈ (colourClasses hG).standard := by
  classical
  set P := colourClasses hG
  set T := realization hE hC₀ ha₀ hG hC₀
  refine T.nsmul_mem (fun n s hs q hq hcls hn => ?_) n s hs
  have hcls' : colourExponent hG (n • s) = colourExponent hG q := congrArg Subtype.val hcls
  obtain ⟨D, rfl⟩ : ∃ D : G.Decomposition I, D.colour = s :=
    exists_decomposition_colour_eq hG (colourClasses_monoid hG ▸ hs.1)
  obtain ⟨Dn, hn₁, hn₂⟩ := D.exists_copies hG hE hC₀ ha₀ n
  obtain ⟨Q, rfl⟩ : ∃ Q : G.Decomposition I, Q.colour = q :=
    exists_decomposition_colour_eq hG (colourClasses_monoid hG ▸ hq)
  rw [← hn₁, Dn.colourExponent_colour hG hE hC₀ ha₀, hn₂,
    Q.colourExponent_colour hG hE hC₀ ha₀] at hcls'
  let keyHom : _ →+ _ := ⟨⟨P.key, (left_eq_add (a := P.key 0)).1
    (by rw [← P.key_add, add_zero])⟩, P.key_add⟩
  -- the parts of the class `x` in `Q`
  let S := Finset.univ.filter fun i => ¬(Q.curve i).BoundsDisc
  let cl : Fin Q.numParts → SimpleClosedCurve.IsotopyClass I F := fun i => Quot.mk _ (Q.curve i)
  have hcard : ∀ x, (S.filter fun i => cl i = x).card = n * D.exponent x := fun x => by
    have h := DFunLike.congr_fun hcls' x
    rw [Finsupp.smul_apply, smul_eq_mul] at h
    rw [h, Decomposition.exponent, Finsupp.finsetSum_apply, Finset.card_filter,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      split_ifs <;> simp_all [cl]
  have hne : ∀ x ∈ D.exponent.support, (S.filter fun i => cl i = x).Nonempty := fun x hx => by
    rw [← Finset.card_pos, hcard]
    exact Nat.mul_pos hn (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hx))
  choose r hr hmin using fun (x : D.exponent.support) => Finset.exists_min_image
    (S.filter fun i => cl i = x.1) (fun i => P.key (ChordCalculus.colour G.sidePos (Q.part i)))
    (hne x.1 x.2)
  let ρ : SimpleClosedCurve.IsotopyClass I F →
      (Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) := fun x =>
    if h : x ∈ D.exponent.support then ChordCalculus.colour G.sidePos (Q.part (r ⟨x, h⟩)) else 0
  set q' := D.exponent.sum fun x m => m • ρ x
  have hρ : ∀ x, ρ x ∈ colours hG.sidePos_injective G.sideDisc := fun x => by
    simp only [ρ]
    split_ifs
    · exact Q.colour_part_mem hG _
    · exact zero_mem _
  refine ⟨q', ?_, ?_, ?_⟩
  · rw [colourClasses_monoid]
    exact sum_mem fun x _ => AddSubmonoid.nsmul_mem _ (hρ x) _
  · calc P.key (n • q') = ∑ x ∈ D.exponent.support, (n * D.exponent x) • keyHom (ρ x) := by
          show keyHom (n • q') = _
          simp only [q', Finsupp.sum, Finset.smul_sum, smul_smul, map_sum, map_nsmul]
      _ ≤ ∑ x ∈ D.exponent.support,
            ∑ i ∈ S.filter (fun i => cl i = x),
              keyHom (ChordCalculus.colour G.sidePos (Q.part i)) :=
          Finset.sum_le_sum fun x hx => by
            rw [← hcard]
            refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
            simp only [ρ, dif_pos hx]
            exact hmin ⟨x, hx⟩ i hi
      _ = ∑ i ∈ S, keyHom (ChordCalculus.colour G.sidePos (Q.part i)) := by
          refine Finset.sum_fiberwise_of_maps_to (fun i hi => Finsupp.mem_support_iff.2 fun h0 =>
            ?_) _
          have := Finset.card_pos.2 (⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩ :
            (S.filter fun j => cl j = cl i).Nonempty)
          rw [hcard, h0] at this
          simp at this
      _ ≤ P.key Q.colour := by
          show _ ≤ keyHom Q.colour
          rw [← map_sum]
          exact P.key_strictMono.monotone
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ _ =>
              Nat.zero_le _)
  · show monomialBasis hE hC₀ ha₀ hG hC₀ (P.cls D.colour) ∈ _
    rw [monomialBasis_apply]
    show SkeinAlgebra.monomial o k₀ a₀ (colourExponent hG D.colour) ∈ _
    rw [D.colourExponent_colour hG hE hC₀ ha₀]
    have hclass : ∀ x ∈ D.exponent.support, ∃ b : k₀,
        SkeinAlgebra.classSkein o k₀ a₀ x = b • C₀.colourVal (ρ x) := fun x hx => by
      obtain ⟨hrS, hrx⟩ := Finset.mem_filter.1 (hr ⟨x, hx⟩)
      obtain ⟨u, hu⟩ := (Q.restrict (fun _ : Fin 1 => r ⟨x, hx⟩)
        (Function.injective_of_subsingleton _)).exists_colourVal_eq_smul hG hC₀ hE
      have hnd : ¬(Q.curve (r ⟨x, hx⟩)).BoundsDisc := (Finset.mem_filter.1 hrS).2
      simp only [BandData.Decomposition.colour, BandData.Decomposition.exponent,
        BandData.Decomposition.trivialCount] at hu
      erw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, if_neg hnd, if_neg hnd] at hu
      rw [pow_zero, mul_one, SkeinAlgebra.monomial_single] at hu
      refine ⟨(↑u⁻¹ : k₀), ?_⟩
      simp only [ρ, dif_pos hx]
      erw [hu]
      rw [smul_smul, Units.inv_mul, one_smul]
      exact congrArg (SkeinAlgebra.classSkein o k₀ a₀) hrx.symm
    have key : ∀ L : List (SimpleClosedCurve.IsotopyClass I F),
        (∀ x ∈ L, x ∈ D.exponent.support) → ∃ b : k₀,
          (L.map (SkeinAlgebra.classSkein o k₀ a₀)).prod =
            b • ((L.map ρ).map C₀.colourVal).prod := by
      intro L
      induction L with
      | nil => exact fun _ => ⟨1, by simp⟩
      | cons x L ih =>
        intro hL
        obtain ⟨hx, hL⟩ := List.forall_mem_cons.1 hL
        obtain ⟨b, hb⟩ := hclass x hx
        obtain ⟨b', hb'⟩ := ih hL
        exact ⟨b * b', by simp only [List.map_cons, List.prod_cons, hb, hb', smul_mul_smul_comm]⟩
    obtain ⟨b, hb⟩ := key (toMultiset D.exponent).toList fun x hx => by
      simpa using hx
    rw [SkeinAlgebra.monomial, hb]
    refine Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono fun c hc => ?_)
      (C₀.prod_colourVal_mem_span _ fun c hc => ?_))
    · refine ⟨by rw [colourClasses_monoid, ← hC₀.colours_eq hG]; exact hc.1,
        P.key_strictMono.monotone (hc.2.trans (le_of_eq ?_))⟩
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList,
        Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
        Finsupp.sum_mapDomain_index (h := fun a n => n • a) (fun _ => zero_smul ℕ _)
          fun _ _ _ => add_smul _ _ _]
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
      exact hC₀.colours_eq hG ▸ hρ x

/-- The shape of the standard colours. -/
def colourShape (hG : IsBandGraph o G) :
    Shape (Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1)) :=
  (colourClasses hG).shape (realization hE hC₀ ha₀ hG hC₀).add_left_mem
    (nsmul_mem_standard hE hC₀ ha₀ hG)

/-- The data of the shape of standard colours in a colour model. -/
def colourData (hG : IsBandGraph o G) (hC : IsColourModel o G k A C) :
    Data (colourShape hE hC₀ ha₀ hG) k (SkeinAlgebra o k A) :=
  (realization hE hC₀ ha₀ hG hC).data (nsmul_mem_standard hE hC₀ ha₀ hG)

/-- The basis consists of the skeins of the standard colours. -/
theorem colourData_basis (hG : IsBandGraph o G) (hC : IsColourModel o G k A C)
    (s : (colourShape hE hC₀ ha₀ hG).L) :
    (colourData hE hC₀ ha₀ hG hC).basis s = C.colourVal s :=
  (realization hE hC₀ ha₀ hG hC).standardBasis_apply s

/-- A member of the basis is a multiple of a simple diagram, and the components of the diagram are
multiples of members at standard colours that add up to its own. -/
theorem exists_colourData_basis_eq_smul (hG : IsBandGraph o G)
    (hC : IsColourModel o G k A C) (s : (colourShape hE hC₀ ha₀ hG).L) :
    ∃ (D : SimpleDiagram I F) (t : Fin D.numComponents → (colourShape hE hC₀ ha₀ hG).L) (c : k),
      (colourData hE hC₀ ha₀ hG hC).basis s = c • SkeinAlgebra.mk o k A D.flatLift ∧
      ∑ i, (t i : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) = s ∧
      ∀ i, ∃ b : k, (colourData hE hC₀ ha₀ hG hC).basis (t i) =
        b • SkeinAlgebra.mk o k A (D.component i).flatLift := by
  classical
  obtain ⟨s, hs⟩ := s
  obtain ⟨D, rfl⟩ := exists_decomposition_colour_eq (I := I) hG
    (colourClasses_monoid hG ▸ hs.1)
  have hnd := not_boundsDisc_of_mem_standard hE hC₀ ha₀ D hs
  let e := (Fintype.equivFin {j // ¬(D.curve j).BoundsDisc}).symm
  have hpart : ∀ j, ChordCalculus.colour G.sidePos (D.part j) ∈ (colourClasses hG).standard :=
    fun j => by
    have hsum : D.colour = ChordCalculus.colour G.sidePos (D.part j) +
        ∑ i ∈ Finset.univ.erase j, ChordCalculus.colour G.sidePos (D.part i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    refine (realization hE hC₀ ha₀ hG hC₀).add_left_mem _ _ ?_ ?_ (hsum ▸ hs) <;>
      rw [colourClasses_monoid]
    exacts [D.colour_part_mem hG j, sum_mem fun i _ => D.colour_part_mem hG i]
  obtain ⟨u, hu⟩ := D.exists_colourVal_eq_smul hG hC hE
  refine ⟨SimpleDiagram.ofCurves D.curve (D.disjoint_curve hG),
    fun i => ⟨_, hpart (e i).1⟩,
    (u : k) * (-((A : k) ^ 2 + (↑A⁻¹ : k) ^ 2)) ^ D.trivialCount, ?_, ?_, fun i => ?_⟩
  · rw [colourData_basis hE hC₀ ha₀ hG hC, ← SkeinAlgebra.monomial_exponent,
      SimpleDiagram.exponent_ofCurves]
    exact hu
  · show ∑ i, ChordCalculus.colour G.sidePos (D.part (e i).1) = D.colour
    rw [e.sum_comp (fun j => ChordCalculus.colour G.sidePos (D.part j.1)),
      ← Finset.sum_subtype Finset.univ (fun j => by simp [hnd j])
      (fun j => ChordCalculus.colour G.sidePos (D.part j))]
    rfl
  · obtain ⟨v, hv⟩ := (D.restrict (fun _ : Fin 1 => (e i).1)
      (Function.injective_of_subsingleton _)).exists_colourVal_eq_smul hG hC hE
    rw [Decomposition.colour, Decomposition.exponent, Decomposition.trivialCount] at hv
    erw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, if_neg (hnd _),
      if_neg (hnd _)] at hv
    rw [SkeinAlgebra.monomial_single] at hv
    exact ⟨_, (colourData_basis hE hC₀ ha₀ hG hC _).trans hv⟩

end Canon.Skein.BandModel

end
