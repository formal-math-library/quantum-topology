import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.CentralClasses
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Copies
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Standard colours and classes of components

Let a skein algebra carry data of a shape in which each member is a multiple of a simple diagram
and the members at summands of its exponent are multiples of the components. When the flat lifts
of distinct multicurves are independent, every standard colour is then determined by the numbers
of components in each isotopy class, and every exponent of a diagram occurs. So disjoint loops have
standard colours with standard sum, and loops with disjoint copies away from compact sets give
central kinds of components.

## Main results

* `Canon.SkeinAlgebra.exists_classes`
* `Canon.SkeinAlgebra.exists_standard_of_disjoint`
* `Canon.SkeinAlgebra.exists_classMap`
-/

noncomputable section

open scoped Manifold ContDiff
open Finsupp (single)
open Module Set Function

namespace Canon.SkeinAlgebra

open StandardFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {k : Type*} [Field k] {A : kˣ} {ι : Type*} {S : Shape ι}

omit [I.Boundaryless] in
/-- Data whose members are multiples of diagrams, compatibly with their components: the
standard colours correspond to the exponents of diagrams, additively in the components. -/
theorem exists_classes (D : Data S k (SkeinAlgebra o k A))
    (hind : LinearIndependent k fun q : Multicurve I F =>
      SkeinAlgebra.mk o k A (Quot.out q).flatLift)
    (hcurves : ∀ s : S.L, ∃ (C : SimpleDiagram I F) (t : Fin C.numComponents → S.L) (c : k),
      D.basis s = c • SkeinAlgebra.mk o k A C.flatLift ∧
      ∑ i, (t i : ι → ℕ) = s ∧
      ∀ i, ∃ a : k, D.basis (t i) = a • (C.component i).skein o k A) :
    ∃ (cls : S.L → SimpleClosedCurve.IsotopyClass I F →₀ ℕ)
      (elt : (SimpleClosedCurve.IsotopyClass I F →₀ ℕ) →+ (ι → ℕ)),
      (∀ s, elt (cls s) = s) ∧ Set.range cls = Set.range SimpleDiagram.exponent ∧
      (∀ (s : S.L) (c : k), ∀ n ∈ Set.range SimpleDiagram.exponent,
        D.basis s = c • monomial o k A n → cls s = n) ∧
      ∀ s, ∃ c : k, c ≠ 0 ∧ D.basis s = c • monomial o k A (cls s) := by
  classical
  set X := Set.range (SimpleDiagram.exponent (I := I) (F := F))
  have hli : LinearIndepOn k (monomial o k A) X := linearIndepOn_monomial o k A hind
  have hlow : IsLowerSet X := SimpleDiagram.isLowerSet_range_exponent
  -- a multiple of a monomial determines its exponent
  have huniq : ∀ (s : S.L) {c c' : k} {n n' : SimpleClosedCurve.IsotopyClass I F →₀ ℕ},
      n ∈ X → n' ∈ X → D.basis s = c • monomial o k A n → D.basis s = c' • monomial o k A n' →
      n = n' := fun s c c' n n' hn hn' h h' => by
    by_contra hne
    obtain ⟨hc, -⟩ := (LinearIndepOn.pair_iff _ hne).1 (hli.mono (Set.pair_subset hn hn')) c (-c')
      (by rw [← h, h', neg_smul, add_neg_cancel])
    exact D.basis.ne_zero s (by rw [h, hc, zero_smul])
  choose C t c hC ht htc using hcurves
  have hbasis : ∀ s, D.basis s = c s • monomial o k A (C s).exponent := fun s => by
    rw [monomial_exponent]
    exact hC s
  have hc0 : ∀ s, c s ≠ 0 := fun s h0 => D.basis.ne_zero s (by rw [hbasis, h0, zero_smul])
  have hcomp : ∀ s i, (C (t s i)).exponent = single (Quot.mk _ ((C s).component i)) 1 :=
    fun s i => by
    obtain ⟨a, ha⟩ := htc s i
    refine huniq (t s i) (c' := a) ⟨_, rfl⟩ (hlow ?_ ⟨C s, rfl⟩) (hbasis _)
      (by rw [ha, monomial_single]; rfl)
    exact Finset.single_le_sum (f := fun j => single (Quot.mk _ ((C s).component j)) (1 : ℕ))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  -- the standard colour of a class
  let τ : SimpleClosedCurve.IsotopyClass I F → ι → ℕ := fun x =>
    if h : ∃ s : S.L, (C s).exponent = single x 1 then (h.choose : ι → ℕ) else 0
  have hinj : ∀ s s' : S.L, (C s).exponent = (C s').exponent → s = s' := fun s s' h => by
    have e : D.basis s = (c s / c s') • D.basis s' := by
      rw [hbasis s, hbasis s', h, smul_smul, div_mul_cancel₀ _ (hc0 s')]
    by_contra hne
    have := congrArg (fun x => D.basis.repr x s) e
    simp [Ne.symm hne] at this
  have hτ : ∀ (s : S.L) x, (C s).exponent = single x 1 → τ x = s := fun s x h => by
    have hex : ∃ s : S.L, (C s).exponent = single x 1 := ⟨s, h⟩
    simp only [τ, dif_pos hex]
    exact congrArg Subtype.val (hinj _ _ (hex.choose_spec.trans h.symm))
  let φ : (SimpleClosedCurve.IsotopyClass I F →₀ ℕ) →+ (ι → ℕ) :=
    Finsupp.liftAddHom fun x => (multiplesHom _) (τ x)
  refine ⟨fun s => (C s).exponent, φ, fun s => ?_, ?_, fun s c' n hn h =>
    huniq s ⟨_, rfl⟩ hn (hbasis s) h, fun s => ⟨c s, hc0 s, hbasis s⟩⟩
  · change φ (C s).exponent = s
    rw [SimpleDiagram.exponent, map_sum]
    conv_rhs => rw [← ht s]
    exact Finset.sum_congr rfl fun i _ => by
      simp [φ, hτ _ _ (hcomp s i)]
  · -- every exponent of a diagram occurs
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun s => ⟨C s, rfl⟩) fun n hn => ?_
    by_contra hno
    have hY : insert n (Set.range fun s => (C s).exponent) ⊆ X :=
      Set.insert_subset hn (Set.range_subset_iff.2 fun s => ⟨C s, rfl⟩)
    refine (hli.mono hY).notMem_span_of_insert hno ?_
    refine (Submodule.span_le.2 ?_) (D.basis.mem_span (monomial o k A n))
    rintro _ ⟨s, rfl⟩
    rw [hbasis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨s, rfl⟩, rfl⟩)

omit [I.Boundaryless] in
/-- **Disjoint loops.** Pairwise disjoint loops bounding no discs are, up to scalars, the members
at non-zero standard colours with standard sum. -/
theorem exists_standard_of_disjoint (D : Data S k (SkeinAlgebra o k A))
    (hind : LinearIndependent k fun q : Multicurve I F =>
      SkeinAlgebra.mk o k A (Quot.out q).flatLift)
    (hcurves : ∀ s : S.L, ∃ (C : SimpleDiagram I F) (t : Fin C.numComponents → S.L) (c : k),
      D.basis s = c • SkeinAlgebra.mk o k A C.flatLift ∧
      ∑ i, (t i : ι → ℕ) = s ∧
      ∀ i, ∃ a : k, D.basis (t i) = a • (C.component i).skein o k A)
    {K : ℕ} (γ : Fin K → SimpleClosedCurve I F)
    (hdisj : Pairwise fun i j => Disjoint (γ i).range (γ j).range)
    (hγ : ∀ i, ¬(γ i).BoundsDisc) :
    ∃ s : Fin K → S.L, (∀ i, (s i : ι → ℕ) ≠ 0) ∧ ∑ i, (s i : ι → ℕ) ∈ S.L ∧
      ∀ i, ∃ a : k, a ≠ 0 ∧ D.basis (s i) = a • (γ i).skein o k A := by
  obtain ⟨cls, elt, helt, hrange, huniq, hbasis⟩ := exists_classes D hind hcurves
  set n := (⟨K, γ, hdisj, hγ⟩ : SimpleDiagram I F).exponent with hn
  have hnX : n ∈ Set.range (SimpleDiagram.exponent (I := I) (F := F)) := ⟨_, hn.symm⟩
  have hle : ∀ i, single (Quot.mk _ (γ i)) 1 ≤ n := fun i =>
    Finset.single_le_sum (f := fun j => single (Quot.mk _ (γ j)) (1 : ℕ))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  have hlow := SimpleDiagram.isLowerSet_range_exponent (I := I) (F := F)
  have hmem : ∀ m ≤ n, ∃ q, cls q = m := fun m hm =>
    hrange.symm.subset (hlow hm hnX)
  choose s hs using fun i => hmem _ (hle i)
  refine ⟨s, fun i h0 => ?_, ?_, fun i => ?_⟩
  · have h := huniq (s i) 1 0 (hlow (a := n) zero_le hnX) (by
      rw [show s i = ⟨0, S.zero_std⟩ from Subtype.ext h0, D.basis_zero, monomial_zero, one_smul])
    rw [hs] at h
    exact one_ne_zero (Finsupp.single_eq_zero.1 h)
  · obtain ⟨q, hq⟩ := hmem n le_rfl
    convert q.2 using 1
    rw [← helt q, hq, hn, SimpleDiagram.exponent, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hs i, helt]
  · obtain ⟨a, ha, h⟩ := hbasis (s i)
    exact ⟨a, ha, by rw [h, hs, monomial_single]; rfl⟩

/-- **Classes of standard colours.** Data whose members are multiples of diagrams, compatibly with
their components, have a class map for loops with disjoint copies away from compact sets. -/
theorem exists_classMap (hE : finrank ℝ E = 2) (D : Data S k (SkeinAlgebra o k A))
    (hind : LinearIndependent k fun q : Multicurve I F =>
      SkeinAlgebra.mk o k A (Quot.out q).flatLift)
    (hcurves : ∀ s : S.L, ∃ (C : SimpleDiagram I F) (t : Fin C.numComponents → S.L) (c : k),
      D.basis s = c • SkeinAlgebra.mk o k A C.flatLift ∧
      ∑ i, (t i : ι → ℕ) = s ∧
      ∀ i, ∃ a : k, D.basis (t i) = a • (C.component i).skein o k A)
    {p : ℕ} (d : Fin p → S.L) (P : Fin p → SimpleClosedCurve I F)
    (hd : ∀ j, ∃ b : k, D.basis (d j) = b • (P j).skein o k A)
    (hP : Injective fun j => (Quot.mk _ (P j) : SimpleClosedCurve.IsotopyClass I F))
    (hloop : ∀ j (K : Set F), IsCompact K → ∃ c : SimpleClosedCurve I F,
      Disjoint c.range K ∧ c.IsIsotopic (P j) ∧ ¬c.BoundsDisc) :
    Nonempty (ClassMap S (SimpleClosedCurve.IsotopyClass I F) d) := by
  classical
  obtain ⟨cls, elt, helt, hrange, huniq, -⟩ := exists_classes D hind hcurves
  have hlow := SimpleDiagram.isLowerSet_range_exponent (I := I) (F := F)
  have hsurj : ∀ n ∈ Set.range (SimpleDiagram.exponent (I := I) (F := F)), ∃ s, cls s = n :=
    fun n hn => hrange.symm.subset hn
  have hexp : ∀ s, ∃ C : SimpleDiagram I F, C.exponent = cls s := fun s =>
    hrange.subset ⟨s, rfl⟩
  have hP1 : ∀ j, single (Quot.mk _ (P j)) 1 ∈
      Set.range (SimpleDiagram.exponent (I := I) (F := F)) := fun j => by
    obtain ⟨e, -, he, heb⟩ := hloop j ∅ isCompact_empty
    obtain ⟨D', hD'⟩ := (SimpleDiagram.empty I F).exists_exponent_eq_add (fun _ : Fin 1 => e)
      (Subsingleton.pairwise) (fun _ => by simp [SimpleDiagram.support, SimpleDiagram.empty])
      fun _ => heb
    refine ⟨D', hD'.trans ?_⟩
    simp [SimpleDiagram.exponent, SimpleDiagram.empty, Quot.sound he]
  refine ⟨{
    cls := cls
    elt := elt
    elt_cls := helt
    P := fun j => Quot.mk _ (P j)
    P_injective := hP
    cls_central := fun j => ?_
    exists_add := fun s j => hsurj _ ?_
    exists_nsmul := fun s n => hsurj _ ?_
    exists_le := fun s f hf => hsurj _ (hlow hf ?_) }⟩
  · obtain ⟨b, hb⟩ := hd j
    exact huniq _ b _ (hP1 j) (by rw [hb, monomial_single]; rfl)
  · obtain ⟨C, hC⟩ := hexp s
    obtain ⟨D', hD'⟩ := C.exists_exponent_eq_add_sum (N := 1) P (fun i K hK => by
      obtain ⟨e, he⟩ := hloop i K hK
      exact ⟨fun _ => e, Subsingleton.pairwise, fun _ => he⟩) {j} (fun _ => 1) fun _ _ => le_rfl
    exact ⟨D', by rw [hD', Finset.sum_singleton, hC]⟩
  · obtain ⟨C, hC⟩ := hexp s
    obtain ⟨D', hD'⟩ := C.exists_exponent_eq_nsmul hE o n
    exact ⟨D', by rw [hD', hC]⟩
  · exact hexp s

end Canon.SkeinAlgebra

end
