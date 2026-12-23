import Canon.Jacobi.GaussianIntegral
import Canon.Jacobi.LinearLabels
import Canon.Lemmas.Jacobi.LabelSum
import Canon.Lemmas.Jacobi.SO3PolynomialProduct
import Canon.Lemmas.Jacobi.Wheeling.Recolour
import Canon.Published3.Jacobi.Substitution

/-!
# Tests for linear changes of variables

The unit matrix changes nothing, a product of matrices gives the composite, the disjoint union goes
to the disjoint union, and a strut goes to the combination of struts that its two labels give.  In
particular `x + y` on both ends of a strut gives a mixed strut, twice.
-/

noncomputable section

namespace Published3.Jacobi

namespace SubstitutionSanity

open _root_.Jacobi TangleSpace TangleDiagram SmallDiagram

variable (k : Type*) [CommRing k] {S T U : Type} [Fintype T] [Fintype U]

theorem mem_legs_iff (D : TangleDiagram S) (l : D.L) (s : S) : l ∈ D.legs s ↔ D.site l = s :=
  ⟨D.site_eq_of_mem, fun h => h ▸ D.mem_legs_site l⟩

/-- Free diagrams with corresponding graphs and colours are identified. -/
theorem iso_of_site {D E : TangleDiagram S} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x))
    (h : ∀ l, E.site (g l) = D.site l) : Iso (fun _ => SiteKind.asterisk) D E :=
  Iso.of_pair f g hpair fun s =>
    (List.perm_ext_iff_of_nodup (E.legs_nodup s) ((D.legs_nodup s).map g.injective)).2 fun l => by
      obtain ⟨l, rfl⟩ := g.surjective l
      rw [List.mem_map_of_injective g.injective, mem_legs_iff, mem_legs_iff, h]

omit [Fintype T] in
theorem site_recolour (D : TangleDiagram S) (i : D.L → T) (l : D.L) :
    (recolour D i).site l = i l := by
  classical
  exact (recolour D i).site_eq_of_mem
    (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))

theorem pair_refl {V L : Type} (G : Diagram V L) (x : HalfEdge V L) :
    G.pair (halfEdgeEquiv (Equiv.refl V) (Equiv.refl L) x) =
      halfEdgeEquiv (Equiv.refl V) (Equiv.refl L) (G.pair x) := by
  rw [halfEdgeEquiv_refl]
  rfl

/-- The value on the class of a diagram: the sum over all ways of picking a new colour for every
leg. -/
theorem substitute_of (A : S → T → k) (D : TangleDiagram S) :
    substitute k A (of k _ D) =
      ∑ i : D.L → T, (∏ l, A (D.site l) (i l)) • of k _ (recolour D i) :=
  lift_of _ _ _ _ _ _ D

omit [Fintype T] in
/-- A diagram with its own colours is the diagram. -/
theorem of_recolour_site (D : TangleDiagram T) :
    of k (fun _ => SiteKind.asterisk) (recolour D D.site) = of k _ D :=
  of_iso (iso_of_site (D := D) (E := recolour D D.site) (Equiv.refl _) (Equiv.refl _)
    (pair_refl D.graph) fun l => site_recolour D D.site l)

/-- The unit matrix changes nothing. -/
theorem substitute_one [DecidableEq T] (x : TangleSpace k (fun _ : T => SiteKind.asterisk)) :
    substitute k (fun s t => if s = t then 1 else 0) x = x := by
  suffices h : substitute k (fun s t : T => if s = t then (1 : k) else 0) = LinearMap.id from
    LinearMap.congr_fun h x
  refine hom_ext fun D => ?_
  rw [substitute_of, Finset.sum_eq_single D.site]
  · rw [Finset.prod_eq_one fun l _ => if_pos rfl, one_smul, of_recolour_site, LinearMap.id_apply]
  · intro i _ hi
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hi
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun h => hl h.symm), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Two changes of variables, one after the other: the matrices are multiplied. -/
theorem substitute_substitute (A : S → T → k) (B : T → U → k)
    (x : TangleSpace k (fun _ : S => SiteKind.asterisk)) :
    substitute k B (substitute k A x) = substitute k (fun s u => ∑ t, A s t * B t u) x := by
  classical
  suffices h : substitute k B ∘ₗ substitute k A = substitute k fun s u => ∑ t, A s t * B t u from
    LinearMap.congr_fun h x
  refine hom_ext fun D => ?_
  rw [LinearMap.comp_apply, substitute_of, substitute_of, map_sum]
  have h1 : ∀ i : D.L → T, substitute k B ((∏ l, A (D.site l) (i l)) • of k _ (recolour D i)) =
      ∑ j : D.L → U, (∏ l, A (D.site l) (i l) * B (i l) (j l)) • of k _ (recolour D j) := by
    intro i
    rw [map_smul, substitute_of, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, Finset.prod_mul_distrib]
    have h2 : ∏ l, B ((recolour D i).site l) (j l) = ∏ l : D.L, B (i l) (j l) :=
      Finset.prod_congr rfl fun l _ => congrArg (fun t => B t (j l)) (site_recolour D i l)
    rw [h2]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, Finset.prod_univ_sum, Fintype.piFinset_univ]

variable {p q : ℕ} (A : Colour p → Colour q → k)

/-- The change of variables between the algebras of coloured open diagrams. -/
abbrev substituteColours : TangleSpace k (colourKinds p) →ₗ[k] TangleSpace k (colourKinds q) :=
  substitute k A

/-- The disjoint union of two coloured diagrams goes to the product of their images. -/
theorem substituteColours_mul (x y : TangleSpace k (colourKinds p)) :
    substituteColours k A (x * y) = substituteColours k A x * substituteColours k A y := by
  induction x using induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
  | hof D =>
    induction y using induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
    | hof E =>
      have h2 : ∀ (i : D.L → Colour q) (j : E.L → Colour q),
          (of k (colourKinds q) (recolour D i) : TangleSpace k (colourKinds q)) *
            of k (colourKinds q) (recolour E j) =
          of k (colourKinds q) (recolour (D.stack E) (Sum.elim i j)) := fun i j => by
        refine (colouredOpenAlgebra.of_mul_of k q _ _).trans (of_iso (iso_of_site
          (D := recolour (D.stack E) (Sum.elim i j)) (E := (recolour D i).stack (recolour E j))
          (Equiv.refl _) (Equiv.refl _) (pair_refl (D.graph.sum E.graph)) ?_))
        rintro (l | l)
        · exact (site_stack_inl (recolour D i) (recolour E j) l).trans
            ((site_recolour D i l).trans (site_recolour (D.stack E) (Sum.elim i j) (.inl l)).symm)
        · exact (site_stack_inr (recolour D i) (recolour E j) l).trans
            ((site_recolour E j l).trans (site_recolour (D.stack E) (Sum.elim i j) (.inr l)).symm)
      have hD := substitute_of k A D
      have hE := substitute_of k A E
      have hDE := substitute_of k A (D.stack E)
      rw [colouredOpenAlgebra.of_mul_of]
      have hmul : substituteColours k A (of k (colourKinds p) D) *
          substituteColours k A (of k (colourKinds p) E) =
          (∑ i : D.L → Colour q, (∏ l, A (D.site l) (i l)) •
            of k (colourKinds q) (recolour D i)) * ∑ i : E.L → Colour q, (∏ l, A (E.site l) (i l)) •
              of k (colourKinds q) (recolour E i) :=
        congrArg₂ (fun a b : TangleSpace k (colourKinds q) => a * b) hD hE
      rw [hmul, Finset.sum_mul_sum, ← Finset.sum_product']
      refine hDE.trans (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow D.L E.L (Colour q))
        _ _ fun c => ?_)
      change _ = ((∏ l, A (D.site l) (c (.inl l))) • of k (colourKinds q) (recolour D (c ∘ .inl))) *
        ((∏ l, A (E.site l) (c (.inr l))) • of k (colourKinds q) (recolour E (c ∘ .inr)))
      rw [smul_mul_smul_comm, h2, Sum.elim_comp_inl_inr]
      refine congrArg (· • of k (colourKinds q) (recolour (D.stack E) c))
        ((Fintype.prod_sum_type fun l : D.L ⊕ E.L => A ((D.stack E).site l) (c l)).trans ?_)
      simp only [site_stack_inl, site_stack_inr]

theorem site_strandChord (a b : Colour p) :
    (strandChord a b).site (0 : Fin 2) = a ∧ (strandChord a b).site (1 : Fin 2) = b :=
  ⟨(strandChord a b).site_eq_of_mem
      (List.mem_append_left _ ((if_pos (rfl : a = a)).symm ▸ List.mem_singleton_self (0 : Fin 2))),
    (strandChord a b).site_eq_of_mem
      (List.mem_append_right _ ((if_pos (rfl : b = b)).symm ▸ List.mem_singleton_self (1 : Fin 2)))⟩

/-- A strut whose ends carry two combinations of colours is the combination of struts that one gets
by expanding. -/
theorem substituteColours_strut (a b : Colour p) :
    substituteColours k A (colouredStrut k a b) =
      ∑ c, ∑ d, (A a c * A b d) • colouredStrut k c d := by
  have h : ∀ i : Fin 2 → Colour q, of k (colourKinds q) (recolour (strandChord a b) i) =
      colouredStrut k (i 0) (i 1) := fun i =>
    of_iso (iso_of_site (D := strandChord (i 0) (i 1)) (E := recolour (strandChord a b) i)
      (Equiv.refl _) (Equiv.refl _) (pair_refl (strandChord a b).graph) fun l => by
        refine (site_recolour (strandChord a b) i l).trans ?_
        fin_cases l
        · exact (site_strandChord (i 0) (i 1)).1.symm
        · exact (site_strandChord (i 0) (i 1)).2.symm)
  refine (substitute_of k A (strandChord a b)).trans ?_
  rw [← Finset.sum_product']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Colour q)) _ _ fun i => ?_
  refine congrArg₂ (· • ·) ?_ (h i)
  refine (Fin.prod_univ_two fun l : Fin 2 => A ((strandChord a b).site l) (i l)).trans ?_
  rw [(site_strandChord a b).1, (site_strandChord a b).2]
  rfl

/-- `x ↦ x + y`: the strut with two ends `x` goes to the sum of the struts `xx`, `yy` and twice
the mixed strut `xy`. -/
theorem double_strut : substituteColours k (fun (_ : Colour 1) (_ : Colour 2) => 1)
      (colouredStrut k 0 0) =
    colouredStrut k 0 0 + (2 : k) • colouredStrut k 0 1 + colouredStrut k 1 1 := by
  rw [substituteColours_strut]
  simp only [Fin.sum_univ_two, mul_one, one_smul]
  have h : colouredStrut k (1 : Colour 2) 0 = colouredStrut k 0 1 :=
    of_iso (colouredOpenAlgebra.iso_strandChord_comm 0 1)
  rw [h, two_smul]
  abel

/-- The mixed strut is there: the image of the strut is not the sum of the same strut in the two
colours. -/
theorem double_strut_ne : substituteColours ℚ (fun (_ : Colour 1) (_ : Colour 2) => 1)
      (colouredStrut ℚ 0 0) ≠ colouredStrut ℚ 0 0 + colouredStrut ℚ 1 1 := by
  rw [double_strut]
  intro h
  have h1 : (2 : ℚ) • colouredStrut ℚ (0 : Colour 2) 1 = 0 := by
    have h2 := sub_eq_zero.2 h
    rw [← h2]
    abel
  have h3 : colouredStrut ℚ (0 : Colour 2) 1 = 0 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
  exact colouredOpenAlgebra.of_strandChord_ne_smul_one ℚ (0 : Colour 2) 1 0
    (h3.trans (zero_smul ℚ _).symm)

/-- The variables multiplied by a number `c`: a diagram with `n` legs is multiplied by `c ^ n`. -/
theorem substitute_scalar [DecidableEq T] (c : k) (D : TangleDiagram T) :
    substitute k (fun s t => if s = t then c else 0) (of k _ D) =
      c ^ Fintype.card D.L • of k (fun _ => SiteKind.asterisk) D := by
  rw [substitute_of, Finset.sum_eq_single D.site]
  · rw [Finset.prod_congr rfl fun l _ => if_pos rfl, Finset.prod_const, Finset.card_univ,
      of_recolour_site]
  · intro i _ hi
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hi
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun h => hl h.symm), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The notation of linear combinations at the legs -/

variable {Y : Type}

theorem isPartialInv_inr : Function.IsPartialInv (Sum.elim Empty.elim id : Empty ⊕ Y → Y)
    fun y => some (Sum.inr y) := fun x y => by
  rcases x with x | x
  · exact x.elim
  · simp [eq_comm]

/-- For a diagram with all its legs free and a linear combination `c` of new variables, the map has
the value that the library writes with the combination `c` at every leg. -/
theorem substitute_eq_ofLabelled [Fintype Y] [DecidableEq Y] (κ : Empty → SiteKind)
    (D : TangleDiagram (Empty ⊕ Unit)) (c : Y →₀ k) :
    substitute k (fun _ => c) (of k _ D) =
      embedSites k (Sum.elim κ fun _ : Y => SiteKind.asterisk) (fun _ => SiteKind.asterisk)
        isPartialInv_inr (by rintro (x | _); exacts [x.elim, rfl])
          (ofLabelled k κ D fun _ => c) := by
  have hfree : ∀ l : D.L, l ∈ D.legs (Sum.inr ()) := fun l => by
    obtain ⟨s, hs⟩ := D.legs_cover l
    rcases s with s | s
    · exact s.elim
    · exact hs
  let e : D.FreeLeg ≃ D.L := Equiv.subtypeUnivEquiv hfree
  rw [substitute_of, ofLabelled, LabelSum.sum_eq_univ, map_sum]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Y)).symm _ _ fun i => ?_
  rw [map_smul, embedSites_of]
  congr 1
  · exact (Fintype.prod_equiv e _ _ fun l => rfl).symm
  · refine of_iso (iso_of_site
      (D := (D.withLabels (i ∘ e)).embedSites isPartialInv_inr) (E := recolour D i)
      (Equiv.refl _) (Equiv.refl _) (pair_refl D.graph) fun l => ?_)
    refine (site_recolour D i l).trans (TangleDiagram.site_eq_of_mem _ ?_).symm
    exact List.mem_map.2 ⟨⟨l, hfree l⟩, List.mem_filter.2 ⟨List.mem_attach _ _, by simp [e]⟩, rfl⟩

end SubstitutionSanity

end Published3.Jacobi

end
