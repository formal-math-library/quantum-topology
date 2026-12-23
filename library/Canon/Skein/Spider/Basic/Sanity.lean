/-
Tests for spiders, pre-spiders, ideals and free linear pre-spiders.
-/
import Canon.Skein.Spider.Basic
import Canon.Skein.Spider.Linear.Sanity
import Canon.Lemmas.Skein.SpiderMorphisms

/-!
# Tests for spiders and pre-spiders

The tensor spider of `ℚ²` obeys all twelve laws and gives the value `2` to a closed loop; the
non-spherical pivotal structure of the pointed category of the integers obeys ten of them.  Each
of three one-dimensional sets of operations breaks a law.  In the free pre-spider a closed loop is
not the empty web, the free linear pre-spider obeys the laws and has no relation between the loop
and the empty web, and the ideal of the `A₁` loop relator is proper and gives that relation in the
quotient.
-/

namespace SpiderBasicSanity

open LinearSpiderSanity TensorWords ChargeCharacter LinearSpiderData

/-- The word with one strand. -/
abbrev x : FreeMonoid Unit := FreeMonoid.of ()

/-- **A spider.**  The tensor spider of `ℚ²` is a spider and its closed loop has the value `2`. -/
theorem tensData_isSpider_and_loop :
    tensData.IsSpider ∧
      (show Tens 1 from tensData.stitch x 1 (tensData.bare x)) [] rfl = 2 :=
  ⟨tensData_isSpider, tensLin_loop⟩

/-- **A pre-spider that is no spider.**  The non-spherical pivotal structure obeys the ten laws
and not the tenth one of the list. -/
theorem pivotalData_isPreSpider_not_isSpider :
    pivotalData.IsPreSpider ∧ ¬ pivotalData.IsSpider :=
  ⟨pivotalData_isPreSpider, pivotalData_not_isSpider⟩

/-- **Not pre-spiders.**  Rotation by `-1`, a unit that is not neutral for the join, and a stitch
that does not straighten a bent strand each break a law. -/
theorem lineData_not_isPreSpider_three :
    ¬ (lineData 1 1 (-1) 1).IsPreSpider ∧ ¬ (lineData 1 2 1 (1 / 2)).IsPreSpider ∧
      ¬ (lineData 1 1 1 2).IsPreSpider := by
  refine ⟨fun h => ?_, fun h => ?_, lineData_not_isPreSpider⟩
  · have := eq_of_heq (h.rotate_one_right 1 (1 : ℚ))
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at this
    norm_num at this
  · have := eq_of_heq (h.join_bare_one (a := 1) (1 : ℚ))
    simp only [one_smul, LinearMap.mul_apply'] at this
    norm_num at this

/-- **The underlying operations.**  The operations underlying the linear tensor spider of `ℚ²` are
those of the tensor spider: they obey the twelve laws, give the closed loop the value `2` and join
two webs by their product, while those underlying linear operations with a stretched stitch are no
pre-spider and those underlying the linear pivotal structure are no spider. -/
theorem toSpiderData_spider_and_nonexamples :
    tensLin.toSpiderData.IsSpider ∧
      (show Tens 1 from tensLin.toSpiderData.stitch x 1 (tensLin.toSpiderData.bare x)) [] rfl = 2 ∧
      (show ℚ from (lineData 3 1 1 1).toSpiderData.join (a := x) (b := x) (5 : ℚ) (7 : ℚ)) = 105 ∧
      ¬ (lineData 1 1 1 2).toSpiderData.IsPreSpider ∧ ¬ pivotalLin.toSpiderData.IsSpider :=
  ⟨tensData_isSpider, tensLin_loop, by norm_num, lineData_not_isPreSpider,
    pivotalData_not_isSpider⟩

/-- **Compound webs.**  In the tensor spider the closed loop has the value `2`. -/
theorem compoundWeb_loop :
    (show Tens 1 from tensData.compoundWeb (fun _ => PEmpty.elim)
      (show SpiderTerm.Web (FreeMonoid Unit) 1 from .stitch x 1 (.bare x))) [] rfl = 2 :=
  tensLin_loop

/-- **A face crossed.**  In a spider on one kind of unoriented strand, half a turn keeps a strand
with a boundaryless web beside it, on whichever side of the strand that web lies. -/
theorem rotate_bare_join (D : SpiderData.{0, 0} (FreeMonoid Unit)) (h : D.IsSpider) (v : D.W 1) :
    HEq (D.rotate x x (cast (congrArg D.W (mul_one (x * x)))
        (D.join (show D.W (x * x) from D.bare x) v)))
      (D.join (show D.W (x * x) from D.bare x) v) := by
  refine (h.rotate_join_one x x _ v).trans ?_
  rw [show D.rotate x x (D.bare x) = (show D.W (x * x) from D.bare x) from
    eq_of_heq (h.rotate_bare x)]

/-! ### Free pre-spiders -/

universe u v

/-- **Compound web principle.**  A map of the labels to the webs of a pre-spider extends to a map
of the free pre-spider that commutes with the operations. -/
theorem exists_free_hom {S : Type u} [Monoid S] [StarMul S] (L : S → Type u)
    (D : SpiderData.{u, u} S) (hD : D.IsPreSpider) (ι : ∀ s, L s → D.W s) :
    ∃ f : ∀ s, (SpiderData.free L).W s → D.W s,
      (∀ s l, f s (Quotient.mk (SpiderData.freeSetoid L s) (.label l)) = ι s l) ∧
        (∀ a, f _ ((SpiderData.free L).bare a) = D.bare a) ∧
        (∀ a b x y, f _ ((SpiderData.free L).join x y) = D.join (f a x) (f b y)) ∧
        (∀ a b x, f _ ((SpiderData.free L).rotate a b x) = D.rotate a b (f _ x)) ∧
        ∀ a b x, f _ ((SpiderData.free L).stitch a b x) = D.stitch a b (f _ x) := by
  refine ⟨fun _ => Quotient.lift (D.compoundWeb ι) fun _ _ h => h D ι hD, fun _ _ => rfl,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro a b x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rfl
  · intro a b x
    induction x using Quotient.inductionOn
    rfl
  · intro a b x
    induction x using Quotient.inductionOn
    rfl

/-- The free pre-spider on one kind of strand and no vertices. -/
abbrev bareFree : SpiderData.{0, 0} (FreeMonoid Unit) :=
  SpiderData.free fun _ : FreeMonoid Unit => PEmpty

/-- **A loop is not the empty web.**  No law of a pre-spider removes a closed loop. -/
theorem bareFree_loop_ne_empty :
    (show bareFree.W 1 from bareFree.stitch x 1 (bareFree.bare x)) ≠
      (show bareFree.W 1 from bareFree.bare 1) := by
  intro h
  have h2 := Quotient.exact h tensData (fun _ => PEmpty.elim) tensData_isSpider.toIsPreSpider
  have h3 := congrArg (fun u : Tens 1 => u [] rfl) h2
  have h4 : (show Tens 1 from tensData.stitch x 1 (tensData.bare x)) [] rfl =
      (show Tens 1 from tensData.bare 1) [] rfl := h3
  have h5 : (2 : ℚ) = (show Tens 1 from tensData.bare 1) [] rfl := tensLin_loop.symm.trans h4
  simp at h5

/-- **The free linear pre-spider is a pre-spider.** -/
theorem free_isPreSpider_test {S : Type u} [Monoid S] [StarMul S] (R : Type v) [CommRing R]
    (L : S → Type u) : (free R L).toSpiderData.IsPreSpider :=
  free_isPreSpider R L

/-- The free linear pre-spider over `ℚ` on one kind of strand and no vertices. -/
noncomputable abbrev lineFree : LinearSpiderData.{0, 0, 0} (FreeMonoid Unit) ℚ :=
  free ℚ fun _ : FreeMonoid Unit => PEmpty

/-- The closed loop less twice the empty web, the loop relator of the `A₁` spider. -/
noncomputable def relator : lineFree.W 1 :=
  (show lineFree.W 1 from lineFree.stitch x 1 (lineFree.bare x)) -
    (2 : ℚ) • (show lineFree.W 1 from lineFree.bare 1)

/-- **Formal combinations.**  In the free linear pre-spider the loop is no multiple of the empty
web. -/
theorem relator_ne_zero (c : ℚ) :
    (show lineFree.W 1 from lineFree.stitch x 1 (lineFree.bare x)) ≠
      c • (show lineFree.W 1 from lineFree.bare 1) := by
  intro h
  have h0 : (show lineFree.W 1 from lineFree.stitch x 1 (lineFree.bare x)) =
      SpiderData.basisWeb ℚ bareFree 1 (bareFree.stitch x 1 (bareFree.bare x)) :=
    Finsupp.mapDomain_single
  rw [h0] at h
  have h' : (Finsupp.single (show bareFree.W 1 from bareFree.stitch x 1 (bareFree.bare x)) (1 : ℚ) :
      bareFree.W 1 →₀ ℚ) = c • Finsupp.single (show bareFree.W 1 from bareFree.bare 1) 1 := h
  rw [Finsupp.smul_single, Finsupp.single_eq_single_iff] at h'
  rcases h' with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact bareFree_loop_ne_empty h1
  · exact one_ne_zero h1

/-! ### Ideals -/

/-- The value in the tensor spider of a formal combination of webs without vertices. -/
noncomputable def eval (s : FreeMonoid Unit) : lineFree.W s →ₗ[ℚ] tensLin.W s :=
  Finsupp.linearCombination ℚ (Quotient.lift (tensData.compoundWeb fun _ => PEmpty.elim)
    fun t t' (h : (SpiderData.freeSetoid _ s).r t t') =>
      h tensData _ tensData_isSpider.toIsPreSpider)

/-- A web of the free pre-spider as a formal combination. -/
noncomputable def gen {s : FreeMonoid Unit} (p : bareFree.W s) : lineFree.W s :=
  Finsupp.single p 1

/-- A property of formal combinations that passes to sums and holds of zero and of the multiples
of basis webs holds of all. -/
theorem lineFree_induction {s : FreeMonoid Unit} {P : lineFree.W s → Prop} (u : lineFree.W s)
    (zero : P 0) (add : ∀ y z, P y → P z → P (y + z))
    (single : ∀ (r : ℚ) (p : bareFree.W s),
      P (r • gen p)) : P u :=
  SpiderData.linearExtension_induction ℚ u zero add single

/-- The value of a basis web. -/
theorem eval_basisWeb {s : FreeMonoid Unit} (p : bareFree.W s) :
    eval s (gen p) =
      Quotient.lift (tensData.compoundWeb fun _ => PEmpty.elim)
        (fun t t' (h : (SpiderData.freeSetoid _ s).r t t') =>
          h tensData _ tensData_isSpider.toIsPreSpider) p :=
  (Finsupp.linearCombination_single ℚ 1 p).trans (one_smul ℚ _)

/-- A join of basis webs is a basis web. -/
theorem join_basisWeb {a b : FreeMonoid Unit} (p : bareFree.W a) (q : bareFree.W b) :
    lineFree.join a b (gen p) (gen q) =
      gen (bareFree.join p q) := by
  show (Finsupp.linearCombination ℚ fun p => Finsupp.lmapDomain ℚ ℚ (bareFree.join p))
    (Finsupp.single p 1) (Finsupp.single q 1) = Finsupp.single _ 1
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.mapDomain_single

/-- Taking values commutes with the operations. -/
theorem eval_hom :
    (∀ (a b : FreeMonoid Unit) u v,
        eval _ (lineFree.join a b u v) = tensLin.join a b (eval a u) (eval b v)) ∧
      (∀ (a b : FreeMonoid Unit) u,
        eval _ (lineFree.rotate a b u) = tensLin.rotate a b (eval _ u)) ∧
      ∀ (a b : FreeMonoid Unit) u,
        eval _ (lineFree.stitch a b u) = tensLin.stitch a b (eval _ u) := by
  refine ⟨fun a b u v => ?_, fun a b u => ?_, fun a b u => ?_⟩
  · induction u using lineFree_induction with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
    | single r p =>
      induction v using lineFree_induction with
      | zero => simp only [map_zero]
      | add y z hy hz => simp only [map_add, hy, hz]
      | single r' q =>
        simp only [map_smul, LinearMap.smul_apply]
        rw [join_basisWeb, eval_basisWeb, eval_basisWeb, eval_basisWeb]
        induction p using Quotient.inductionOn
        induction q using Quotient.inductionOn
        rfl
  · induction u using lineFree_induction with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | single r p =>
      simp only [map_smul]
      rw [show lineFree.rotate a b (gen p) =
        gen (bareFree.rotate a b p) from Finsupp.mapDomain_single,
        eval_basisWeb, eval_basisWeb]
      induction p using Quotient.inductionOn
      rfl
  · induction u using lineFree_induction with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | single r p =>
      simp only [map_smul]
      rw [show lineFree.stitch a b (gen p) =
        gen (bareFree.stitch a b p) from Finsupp.mapDomain_single,
        eval_basisWeb, eval_basisWeb]
      induction p using Quotient.inductionOn
      rfl

/-- **A kernel is an ideal.**  The combinations of value zero in the tensor spider. -/
noncomputable def evalKer : lineFree.Ideal where
  carrier s := LinearMap.ker (eval s)
  rotate_mem h := by
    rw [LinearMap.mem_ker, eval_hom.2.1, LinearMap.mem_ker.1 h, map_zero]
  stitch_mem h := by
    rw [LinearMap.mem_ker, eval_hom.2.2, LinearMap.mem_ker.1 h, map_zero]
  join_mem_left v h := by
    rw [LinearMap.mem_ker, eval_hom.1, LinearMap.mem_ker.1 h, map_zero, LinearMap.zero_apply]
  join_mem_right u h := by
    rw [LinearMap.mem_ker, eval_hom.1, LinearMap.mem_ker.1 h, map_zero]

/-- The relators of the `A₁` spider with loop value `2`. -/
noncomputable def loopRelators (s : FreeMonoid Unit) : Set (lineFree.W s) :=
  {u | ∃ h : s = 1, h ▸ u = relator}

/-- **The ideal of the loop relator is proper.**  It contains the relator and not the empty
web. -/
theorem loop_ideal :
    relator ∈ (lineFree.idealSpan loopRelators).carrier 1 ∧
      (show lineFree.W 1 from lineFree.bare 1) ∉ (lineFree.idealSpan loopRelators).carrier 1 := by
  refine ⟨(Submodule.mem_iInf _).2 fun J => J.2 1 ⟨rfl, rfl⟩, fun h => ?_⟩
  have hT : ∀ s, loopRelators s ⊆ evalKer.carrier s := by
    rintro s u ⟨rfl, hu⟩
    obtain rfl : u = relator := hu
    refine LinearMap.mem_ker.2 (funext fun w => funext fun hw => ?_)
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hw
    have hb : ∀ a : FreeMonoid Unit, eval _ (lineFree.bare a) = tensLin.bare a :=
      fun a => eval_basisWeb (bareFree.bare a)
    have e : eval 1 relator = (show tensLin.W 1 from tensLin.stitch x 1 (tensLin.bare x)) -
        (2 : ℚ) • (show tensLin.W 1 from tensLin.bare 1) := by
      rw [relator, map_sub, map_smul]
      exact congrArg₂ (· - ·) ((eval_hom.2.2 x 1 _).trans (congrArg _ (hb x)))
        (congrArg ((2 : ℚ) • ·) (hb 1))
    rw [e]
    change (show Tens 1 from tensLin.stitch x 1 (tensLin.bare x)) [] rfl -
      2 * (show Tens 1 from tensLin.bare 1) [] rfl = 0
    rw [tensLin_loop]
    simp [tensLin]
  have h0 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 h ⟨evalKer, hT⟩)
  have h1 : (show Tens 1 from tensLin.bare 1) [] rfl = 0 :=
    congrArg (fun u : Tens 1 => u [] rfl) ((eval_basisWeb (bareFree.bare 1)).symm.trans h0)
  simp [tensLin] at h1

/-- **Join with any web.**  An ideal of the tensor spider with the empty web contains every
web. -/
theorem ideal_eq_top_of_empty_mem (I : tensLin.Ideal) (h : tensLin.bare 1 ∈ I.carrier _)
    (u : tensLin.W x) : u ∈ I.carrier x := by
  have h1 := I.join_mem_left u h
  have e : tensLin.join _ x (tensLin.bare 1) u = u := by
    refine funext fun w => funext fun hw => ?_
    change (show Tens (1 * star 1) from tensData.bare 1) (w.take 0) rfl *
      (show Tens x from u) (w.drop 0) hw = (show Tens x from u) w hw
    simp
  exact e ▸ h1

/-- **Quotients.**  The quotient of a linear pre-spider by an ideal is a linear pre-spider. -/
theorem quotient_free_isPreSpider :
    (lineFree.quotient (lineFree.idealSpan loopRelators)).toSpiderData.IsPreSpider :=
  quotient_isPreSpider _ _ (free_isPreSpider _ _)

end SpiderBasicSanity
