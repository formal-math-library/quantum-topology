import Canon.DerivedGeometry.DG.OperatorCategory.Sanity
import Canon.Lemmas.SatakeTheory.GroundLinear.SingleMaps
import Canon.Lemmas.SatakeTheory.GroundLinear.UnitProduct
import Canon.Lemmas.SatakeTheory.GroundLinear.UniversalEdges
import Canon.SatakeTheory.ActionTuple
import Mathlib.Algebra.Homology.Homotopy

/-!
# Checks of the operator category of the action of complexes on complexes of modules

Tuples can be put together from any members.  Single complexes of `A`-modules have the chain maps of
complexes of `A`-modules as maps, tuples of complexes of `k`-modules the multilinear maps.  A map
into a complex of `A`-modules takes exactly one.  Exchanging two members of odd degree gives a sign,
and a bilinear map takes the boundaries of a complex of `k`-modules to maps homotopic to zero.  The
tensor product with the complex `k` in degree zero changes nothing.  Over a field all tensor
products exist, with the action of `A`.
-/

namespace SatakeTheory.ActionTupleSanity

universe u

open CategoryTheory DirectSum Simplicial InfinityCat DerivedGeometry DerivedGeometry.Koszul

section Maps

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The maps between single complexes of `A`-modules are the chain maps. -/
theorem bijective_single_map (K L : ChainComplex (ModuleCat.{u} A) ℤ) :
    Function.Bijective ((ActionTuple.single k A).map : (K ⟶ L) → _) :=
  ActionTuple.bijective_single_map K L

/-- The maps between tuples of complexes of `k`-modules are those of semifree complexes. -/
theorem bijective_ofComplexes_map (X Y : SemifreeOperators (groundAlgebra k)) :
    Function.Bijective ((ActionTuple.ofComplexes k A).map : (X ⟶ Y) → _) :=
  ⟨fun _ _ h => Subtype.ext (congrArg (fun F => F.1) h),
    fun F => ⟨⟨F.1, groundAlgebra_hom_ext _ _⟩, rfl⟩⟩

/-- A sum of truth values that is one has one true term. -/
theorem existsUnique_of_sum_eq_one {p : ℕ} {S : Finset (Fin p)} {c : Fin p → Bool}
    (h : ∑ a ∈ S, (c a).toNat = 1) : ∃! a, a ∈ S ∧ c a = true := by
  have h' : (S.filter fun a => c a = true).card = 1 := by
    refine (Finset.card_filter _ _).trans (Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h)
    cases c a <;> rfl
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h'
  have key : ∀ b, (b ∈ S ∧ c b = true) ↔ b = a := fun b =>
    Finset.mem_filter.symm.trans (ha ▸ Finset.mem_singleton)
  exact ⟨a, (key a).2 rfl, fun b hb => (key b).1 hb⟩

/-- A map into a complex of `A`-modules takes exactly one complex of `A`-modules. -/
theorem existsUnique_isRight {X Y : ActionTuple k A} (F : X ⟶ Y) {j : Fin Y.index.card}
    (hj : (Y.obj j).isRight) : ∃! a, F.1.indexHom a = some j ∧ (X.obj a).isRight := by
  simp_rw [← mem_fibre]
  exact existsUnique_of_sum_eq_one ((F.2 j).1.trans (by rw [hj]; rfl))

/-- No map into a complex of `k`-modules takes a complex of `A`-modules. -/
theorem indexHom_ne_of_isRight {X Y : ActionTuple k A} (F : X ⟶ Y) {j : Fin Y.index.card}
    (hj : (Y.obj j).isLeft) {a : Fin X.index.card} (ha : (X.obj a).isRight) :
    F.1.indexHom a ≠ some j := fun h => by
  have h₀ : ∑ a ∈ fibre F.1.indexHom j, (X.obj a).isRight.toNat = 0 := by
    rw [(F.2 j).1]
    cases hY : Y.obj j with
    | inl _ => rfl
    | inr _ => simp [hY] at hj
  have := Finset.sum_eq_zero_iff.1 h₀ a (mem_fibre.2 h)
  simp [ha] at this

/-- The sum of the terms of a complex of `A`-modules keeps its homology. -/
theorem homologyVanishes_total_iff (K : ChainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    (total k K).HomologyVanishes n ↔ K.ExactAt n := by
  rw [K.exactAt_iff' (n + 1) n (n - 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  refine ⟨fun h x hx => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, rfl⟩, hy⟩ := h (x := term K n x) ⟨⟨x, rfl⟩, (totalDifferential_term K n x).trans
      ((congrArg (term K (n - 1)) hx).trans (map_zero _))⟩
    exact ⟨y, term_injective K n ((totalDifferential_term' rfl y).symm.trans hy)⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨y, hy⟩ := h x (d_eq_zero_of_mem_cycles (k := k) ⟨⟨x, rfl⟩, hx⟩)
    exact ⟨term K (n + 1) y, ⟨y, rfl⟩, (totalDifferential_term' rfl y).trans (congrArg _ hy)⟩

attribute [local instance] groundModule in
/-- Over the algebra `k` itself, linearity is no further condition. -/
theorem isActionMap_of_sum_eq {X Y : ActionTuple k k} (F : X.toModuleTuple ⟶ Y.toModuleTuple)
    (h : ∀ j, ∑ a ∈ fibre F.indexHom j, (X.obj a).isRight.toNat = (Y.obj j).isRight.toNat) :
    ActionTuple.IsActionMap F := by
  obtain ⟨φ, α, F⟩ := F
  obtain rfl : φ = 𝟙 _ := groundAlgebra_hom_ext _ _
  refine fun j => ⟨h j, fun b x => ?_⟩
  have hb : b ∈ groundDeg k 0 := by simp [groundDeg]
  have hleft : ∀ e : ActionEntry k k, e.isRight = false → ∀ y, ActionEntry.scalar b e y = y := by
    rintro (_ | _) h y
    · rfl
    · cases h
  have hright : ∀ e : ActionEntry k k, e.isRight = true →
      (∀ z : e.toDGModule.Homog, ActionEntry.scale b z = z.smul b hb) ∧
        ∀ y, ActionEntry.scalar b e y = b • y := by
    rintro (_ | _) h
    · cases h
    · exact ⟨fun z => DGModule.Homog.ext (zero_add _).symm rfl, fun y => rfl⟩
  cases hj : (Y.obj j).isRight with
  | false =>
    have h₀ : ∀ a ∈ fibre α j, (X.obj a).isRight = false := fun a ha =>
      Bool.toNat_eq_zero.1 (Finset.sum_eq_zero_iff.1 ((h j).trans (by rw [hj]; rfl)) a ha)
    rw [hleft _ hj]
    exact (F j).congr' fun a ha => ActionEntry.scale_of_left b (h₀ a ha) (x a)
  | true =>
    obtain ⟨a, ⟨ha, haR⟩, huniq⟩ := existsUnique_of_sum_eq_one ((h j).trans (by rw [hj]; rfl))
    rw [(hright _ hj).2]
    refine Eq.trans ((F j).congr' fun c hc => ?_) (((F j).map_smul' ha x b hb).trans ?_)
    · by_cases hca : c = a
      · subst hca
        rw [(hright _ haR).1]
        exact (Function.update_self c ((x c).smul b hb) x).symm
      · have hc' : (X.obj c).isRight = false := Bool.eq_false_iff.2 fun h => hca (huniq c ⟨hc, h⟩)
        rw [ActionEntry.scale_of_left b hc']
        exact (Function.update_of_ne hca ((x a).smul b hb) x).symm
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      rfl

open OperatorCategorySanity in
/-- Members can be forgotten: over an inert map of positions there is a strongly coCartesian map to
the tuple of the members that are kept. -/
theorem exists_inert_lift (X : ActionTuple k A) {n : FinPtd.{u}} (α : X.index ⟶ n)
    (hα : ∀ j, ∃! a, α a = some j) :
    ∃ (T : Fin n.card → ActionEntry k A) (u : X ⟶ ⟨n, T⟩), u.1.indexHom = α ∧
      (ActionTuple.toFinPtd k A).IsStronglyCocartesian ((ActionTuple.toFinPtd k A).map u) u ∧
        ∀ a j, α a = some j → T j = X.obj a := by
  let l : Fin n.card → Fin X.index.card := lift (X := X.toModuleTuple) α hα
  have hl : ∀ {a j}, α a = some j → l j = a := lift_eq (X := X.toModuleTuple) α hα
  have hfibre : ∀ j, Koszul.fibre α j = {l j} := fun j => by
    ext a
    rw [mem_fibre, Finset.mem_singleton]
    exact ⟨fun h => (hl h).symm, fun h => h ▸ map_lift (X := X.toModuleTuple) α hα j⟩
  let u : X ⟶ ⟨n, fun j => X.obj (l j)⟩ :=
    ⟨push (X := X.toModuleTuple) α hα, fun j => ⟨by
      change ∑ a ∈ Koszul.fibre α j, _ = _
      rw [hfibre, Finset.sum_singleton], fun _ _ => rfl⟩⟩
  have hu : ActionTuple.IsUniversalMap u := fun Z β F hF => by
    obtain ⟨h₁, h₂⟩ := push_pull (X := X.toModuleTuple) α hα β F hF
    refine ⟨pull (X := X.toModuleTuple) α hα ≫ F, ⟨h₁, h₂⟩, fun G hG => ?_⟩
    rw [← hG.2]
    exact (Category.id_comp G).symm.trans ((congrArg (· ≫ G)
      (pull_push (X := X.toModuleTuple) α hα).symm).trans (Category.assoc _ _ _))
  exact ⟨_, u, rfl, hu.isStronglyCocartesian, fun a j h => congrArg X.obj (hl h)⟩

/-- Members can be put together in any order: for finitely many tuples with one member there is a
tuple with strongly coCartesian maps to them, the `i`-th of which keeps the `i`-th member. -/
theorem exists_tuple_of_members {n : ℕ} (Y : Fin n → ActionTuple k A)
    (hY : ∀ i, (Y i).index.card = 1) :
    ∃ (X : ActionTuple k A) (p : ∀ i, X ⟶ Y i), X.index.card = n ∧ ∀ i,
      (ActionTuple.toFinPtd k A).IsStronglyCocartesian ((ActionTuple.toFinPtd k A).map (p i))
        (p i) ∧ ∀ a, ((p i).1.indexHom a).isSome ↔ (a : ℕ) = i := by
  have h : ∀ i, ∃ t, Y i = ⟨FinPtd.of 1, fun _ => t⟩ := fun i => by
    have h := hY i
    generalize Y i = Z at h
    obtain ⟨⟨_⟩, f⟩ := Z
    obtain rfl : _ = 1 := h
    exact ⟨f (0 : Fin 1), congrArg (ActionTuple.mk (FinPtd.of 1))
      (funext fun a => congrArg f (Subsingleton.elim (α := Fin 1) a 0))⟩
  choose t ht using h
  obtain rfl : Y = fun i => ⟨FinPtd.of 1, fun _ => t i⟩ := funext ht
  have hρ : ∀ (i a : Fin n) (j : Fin 1), FinPtd.rho.{u} n i a = some j ↔ a = i := fun i a j => by
    rw [Subsingleton.elim j 0]
    exact ⟨fun h => by_contra fun hne => by simp [FinPtd.rho, hne] at h, fun h => by
      simp [FinPtd.rho, h]⟩
  have h : ∀ i, ∃ p : (⟨FinPtd.of n, t⟩ : ActionTuple k A) ⟶ ⟨FinPtd.of 1, fun _ => t i⟩,
      p.1.indexHom = FinPtd.rho n i ∧
        (ActionTuple.toFinPtd k A).IsStronglyCocartesian ((ActionTuple.toFinPtd k A).map p) p :=
    fun i => by
      obtain ⟨T, p, hp, hc, hT⟩ := exists_inert_lift (⟨FinPtd.of n, t⟩ : ActionTuple k A)
        (FinPtd.rho n i) fun j => ⟨i, (hρ i i j).2 rfl, fun a => (hρ i a j).1⟩
      obtain rfl : T = fun _ => t i := funext fun j => hT i j ((hρ i i j).2 rfl)
      exact ⟨p, hp, hc⟩
  choose p hp hc using h
  refine ⟨_, p, rfl, fun i => ⟨hc i, fun a => ?_⟩⟩
  rw [hp, Option.isSome_iff_exists, ← Fin.ext_iff (b := i)]
  exact ⟨fun ⟨j, h⟩ => (hρ i a j).1 h, fun h => ⟨0, (hρ i a 0).2 h⟩⟩

end Maps

section Exchange

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The positions over one position under the exchange. -/
theorem fibre_exchange : ∀ j : Fin 2, fibre (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a)) j =
    {Equiv.swap (0 : Fin 2) 1 j} := by
  decide

/-- The exchange of two members. -/
noncomputable def exchange (e : Fin 2 → ActionEntry k A) : (⟨FinPtd.of 2, e⟩ : ActionTuple k A) ⟶
    ⟨FinPtd.of 2, fun a => e (Equiv.swap (0 : Fin 2) 1 a)⟩ :=
  ⟨{ algHom := 𝟙 _
     indexHom := fun a => some (Equiv.swap (0 : Fin 2) 1 a)
     maps := fun j => MultilinearMap.proj _ (Equiv.swap (0 : Fin 2) 1 j) _ (fibre_exchange j) },
    fun j => ⟨by
      change ∑ a ∈ fibre (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a)) j, _ = _
      rw [fibre_exchange, Finset.sum_singleton], fun _ _ => rfl⟩⟩

/-- After the exchange a bilinear map carries the sign of two odd degrees. -/
theorem exchange_comp (e : Fin 2 → ActionEntry k A) {Y : ActionTuple k A} {j : Fin Y.index.card}
    (μ : (⟨FinPtd.of 2, fun a => e (Equiv.swap (0 : Fin 2) 1 a)⟩ : ActionTuple k A) ⟶ Y)
    (hμ : ∀ a, μ.1.indexHom a = some j) (x : ∀ a, (e a).toDGModule.Homog) :
    ((exchange e ≫ μ).1.maps j).toFun x =
      (((x 0).degree * (x 1).degree).negOnePow : ℤ) •
        (μ.1.maps j).toFun fun a => x (Equiv.swap (0 : Fin 2) 1 a) := by
  have hS : fibre ((exchange e ≫ μ).1.indexHom) j = (Finset.univ : Finset (Fin 2)) :=
    Finset.eq_univ_iff_forall.2 fun a => mem_fibre.2 (hμ (Equiv.swap (0 : Fin 2) 1 a))
  have hc : crossing (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a)) Finset.univ
      (fun a => (x a).degree) = (x 0).degree * (x 1).degree := by
    simp [crossing, Fin.sum_univ_two, Crosses]
  change ((crossing _ (fibre ((exchange e ≫ μ).1.indexHom) j) _).negOnePow : ℤ) •
    (μ.1.maps j).toFun _ = _
  rw [hS]
  refine congrArg₂ (fun (c : ℤ) w => (c.negOnePow : ℤ) • w) hc
    ((μ.1.maps j).congr' fun a _ => DGModule.Homog.ext ?_ rfl)
  change ∑ b ∈ fibre (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a)) a, (x b).degree = _
  rw [fibre_exchange, Finset.sum_singleton]

end Exchange

section Homotopy

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {V : SemifreeModule (groundAlgebra k).obj} {K L : ChainComplex (ModuleCat.{u} A) ℤ}

/-- An element of a complex of `k`-modules and one of a complex of `A`-modules. -/
def pair (v : V.toDGModule.Homog) (x : (total k K).Homog) :
    ∀ a : Fin 2, ((![.inl V, .inr K] : Fin 2 → ActionEntry k A) a).toDGModule.Homog :=
  Fin.cases v fun a => Fin.cases x (fun a => a.elim0) a

/-- A term of a complex, as a homogeneous element. -/
noncomputable def homogTerm {n : ℤ} (x : K.X n) : (total k K).Homog := ⟨n, term K n x, ⟨x, rfl⟩⟩

/-- The differential of a value of a bilinear map has the sign of the Koszul rule. -/
theorem d_pair (β : (⟨FinPtd.of 2, ![.inl V, .inr K]⟩ : ActionTuple k A) ⟶
      (ActionTuple.single k A).obj L) (hβ : ∀ a, β.1.indexHom a = some (0 : Fin 1))
    (v : V.toDGModule.Homog) (x : (total k K).Homog) :
    (total k L).d ((β.1.maps (0 : Fin 1)).toFun (pair v x)) =
      (β.1.maps (0 : Fin 1)).toFun (pair v.boundary x) +
        (v.degree.negOnePow : ℤ) • (β.1.maps (0 : Fin 1)).toFun (pair v x.boundary) := by
  have hS : fibre β.1.indexHom (0 : Fin 1) = (Finset.univ : Finset (Fin 2)) :=
    Finset.eq_univ_iff_forall.2 fun a => mem_fibre.2 (hβ a)
  generalize β.1.maps (0 : Fin 1) = B
  revert B
  rw [hS]
  intro B
  have h₀ : before (Finset.univ : Finset (Fin 2)) 0 (fun a => (pair v x a).degree) = 0 :=
    Finset.sum_eq_zero fun a _ => if_neg (Fin.not_lt_zero a)
  have h₁ : before (Finset.univ : Finset (Fin 2)) 1 (fun a => (pair v x a).degree) = v.degree :=
    (Fin.sum_univ_two _).trans (add_zero v.degree)
  refine (B.d_apply' (pair v x)).trans ((Fin.sum_univ_two _).trans ?_)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (congrArg₂ (fun (c : ℤ) w => (c.negOnePow : ℤ) • w) h₀ (congrArg B.toFun ?_)).trans
      (by rw [Int.negOnePow_zero, Units.val_one, one_smul])
    exact funext (Fin.forall_fin_two.2
      ⟨Function.update_self _ _ _, Function.update_of_ne Fin.zero_ne_one.symm _ _⟩)
  · refine congrArg₂ (fun (c : ℤ) w => (c.negOnePow : ℤ) • w) h₁ (congrArg B.toFun ?_)
    exact funext (Fin.forall_fin_two.2
      ⟨Function.update_of_ne Fin.zero_ne_one _ _, Function.update_self _ _ _⟩)

/-- A bilinear map takes a boundary to a map that is homotopic to zero: the homotopy is the value at
the element whose boundary it is. -/
theorem exists_homotopy_of_boundary (β : (⟨FinPtd.of 2, ![.inl V, .inr K]⟩ : ActionTuple k A) ⟶
      (ActionTuple.single k A).obj L) (hβ : ∀ a, β.1.indexHom a = some (0 : Fin 1))
    (v : V.toDGModule.Homog) (hv : v.degree = 1) :
    ∃ f : K ⟶ L, Nonempty (Homotopy f 0) ∧ ∀ n (x : K.X n),
      term L n (f.f n x) = (β.1.maps (0 : Fin 1)).toFun (pair v.boundary (homogTerm x)) := by
  have hS : fibre β.1.indexHom (0 : Fin 1) = (Finset.univ : Finset (Fin 2)) :=
    Finset.eq_univ_iff_forall.2 fun a => mem_fibre.2 (hβ a)
  let b : ∀ n, K.X n → ⨁ n, L.X n := fun n x =>
    (β.1.maps (0 : Fin 1)).toFun (pair v (homogTerm x))
  have hb : ∀ n (x : K.X n), ∃ y : L.X (n + 1), term L (n + 1) y = b n x := fun n x => by
    have h := (β.1.maps (0 : Fin 1)).mem' (pair v (homogTerm x))
    have e : ∑ a ∈ fibre β.1.indexHom (0 : Fin 1), (pair v (homogTerm x) a).degree = n + 1 := by
      rw [hS]
      exact (Fin.sum_univ_two _).trans ((congrArg (· + n) hv).trans (add_comm 1 n))
    rw [e] at h
    exact h
  have hslot : ∀ x y : (total k K).Homog, DGModule.slot (pair v x) 1 y = pair v y := fun x y =>
    funext (Fin.forall_fin_two.2
      ⟨Function.update_of_ne Fin.zero_ne_one _ _, Function.update_self _ _ _⟩)
  have hadd : ∀ n (x y : K.X n), b n (x + y) = b n x + b n y := fun n x y => by
    have h := (β.1.maps (0 : Fin 1)).map_add' (a := (1 : Fin 2)) (mem_fibre.2 (hβ _))
      (pair v (homogTerm x)) (term K n x) (term K n y) ⟨x, rfl⟩ ⟨y, rfl⟩
    refine Eq.trans (congrArg (β.1.maps (0 : Fin 1)).toFun ?_) (h.trans
      (congrArg₂ (· + ·) (congrArg _ (hslot _ _)) (congrArg _ (hslot _ _))))
    refine Eq.trans ?_ (hslot (homogTerm x) ⟨n, term K n x + term K n y, _⟩).symm
    exact congrArg (pair v) (DGModule.Homog.ext rfl (map_add (term K n) x y))
  have hsmul : ∀ n (a : A) (x : K.X n), b n (a • x) = a • b n x := fun n a x => by
    refine Eq.trans (congrArg (β.1.maps (0 : Fin 1)).toFun ?_)
      ((β.2 (0 : Fin 1)).2 a (pair v (homogTerm x)))
    exact funext (Fin.forall_fin_two.2
      ⟨rfl, DGModule.Homog.ext rfl ((term K n).map_smul a x)⟩)
  choose s hs using hb
  let h : ∀ i j, (ComplexShape.down ℤ).Rel j i → (K.X i ⟶ L.X j) := fun i j hij =>
    ModuleCat.ofHom
    { toFun := fun x => (show i + 1 = j from hij) ▸ s i x
      map_add' := fun x y => by
        obtain rfl : i + 1 = j := hij
        exact term_injective L _ (by rw [map_add, hs, hs, hs, hadd])
      map_smul' := fun a x => by
        obtain rfl : i + 1 = j := hij
        exact term_injective L _ (by rw [RingHom.id_apply, map_smul, hs, hs, hsmul]) }
  refine ⟨Homotopy.nullHomotopicMap' h, ⟨Homotopy.nullHomotopy' h⟩, fun n x => ?_⟩
  have hn : (n - 1) + 1 = n := sub_add_cancel n 1
  rw [Homotopy.nullHomotopicMap'_f (k₂ := n + 1) (k₁ := n) (k₀ := n - 1) rfl hn]
  have hh : ∀ i j hij (y : K.X i), term L j (h i j hij y) = b i y := fun i j hij y => by
    obtain rfl : i + 1 = j := hij
    exact hs i y
  have hd := d_pair β hβ v (homogTerm x)
  rw [hv, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
    ← sub_eq_add_neg] at hd
  refine Eq.trans ?_ (eq_add_of_sub_eq' hd.symm).symm
  refine (map_add (term L n) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (hh (n - 1) n hn _).trans
      (congrArg (fun y => (β.1.maps (0 : Fin 1)).toFun (pair v y)) ?_)
    exact DGModule.Homog.ext rfl (totalDifferential_term K n x).symm
  · refine (totalDifferential_term' (K := L) rfl _).symm.trans (congrArg (totalDifferential L) ?_)
    exact hh n (n + 1) rfl x

/-- The tensor product of the complex `k` in degree zero and a complex `K` of `A`-modules is `K`,
with the bilinear map that takes `1` and `x` to `x`. -/
theorem exists_tensor_unit (K : ChainComplex (ModuleCat.{u} A) ℤ) :
    ∃ u : (⟨FinPtd.of 2, ![.inl (SemifreeModule.unit (groundAlgebra k).obj), .inr K]⟩ :
      ActionTuple k A) ⟶ (ActionTuple.single k A).obj K,
      (ActionTuple.toFinPtd k A).map u = FinPtd.fold 2 ∧
        (ActionTuple.toFinPtd k A).IsStronglyCocartesian ((ActionTuple.toFinPtd k A).map u) u ∧
        ∀ x : (total k K).Homog, (u.1.maps (0 : Fin 1)).toFun
          (pair ((SemifreeModule.unit (groundAlgebra k).obj).gen PUnit.unit) x) = x.val :=
  ⟨ActionTuple.toModule K, rfl, (ActionTuple.isUniversalMap_toModule K).isStronglyCocartesian,
    fun x => (congrArg (algebraMap k A · • (show ⨁ n, K.X n from x.val))
      ActionTuple.coefficient_gen).trans ((congrArg (· • (show ⨁ n, K.X n from x.val))
        (map_one (algebraMap k A))).trans (one_smul A _))⟩

end Homotopy

section Tensor

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- Over a field a complex of vector spaces and a complex of `A`-modules have a tensor product: a
complex of `A`-modules with the universal bilinear map of complexes of vector spaces. -/
theorem exists_tensor (V : SemifreeModule (groundAlgebra k).obj)
    (K : ChainComplex (ModuleCat.{u} A) ℤ) :
    ∃ (T : ChainComplex (ModuleCat.{u} A) ℤ) (u : (⟨FinPtd.of 2, ![.inl V, .inr K]⟩ :
      ActionTuple k A) ⟶ (ActionTuple.single k A).obj T),
      (∀ a, u.1.indexHom a = some (0 : Fin 1)) ∧
        ∀ (Z : ModuleTuple.{u} k) (β : FinPtd.of 1 ⟶ Z.index) F,
          F.indexHom = u.1.indexHom ≫ β → ∃! G, G.indexHom = β ∧ u.1 ≫ G = F := by
  let X : ActionTuple k A := ⟨FinPtd.of 2, ![.inl V, .inr K]⟩
  have hX : ∀ j : Fin 1, ∑ a ∈ fibre (fun _ : Fin 2 => some (0 : Fin 1)) j,
      (X.obj a).isRight.toNat = 1 := fun j => by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    refine (congrArg (fun S => ∑ a ∈ S, (X.obj a).isRight.toNat)
      (show Koszul.fibre _ _ = (Finset.univ : Finset (Fin 2)) by decide)).trans ?_
    exact Fin.sum_univ_two fun a => (X.obj a).isRight.toNat
  obtain ⟨T, u, hu, huniv⟩ := ActionTuple.exists_universal X (m := 1)
    (fun _ : Fin 2 => some (0 : Fin 1)) fun j => (hX j).le
  have hT : (T 0).isRight = true := by
    have h := (u.2 (0 : Fin 1)).1.symm.trans
      ((congrArg (fun α : Fin 2 → Option (Fin 1) => ∑ a ∈ fibre α 0, (X.obj a).isRight.toNat)
        hu).trans (hX 0))
    exact Bool.toNat_eq_one.1 h
  obtain ⟨T', hT'⟩ := Sum.isRight_iff.1 hT
  obtain rfl : T = fun _ => .inr T' := funext fun j => by rw [Subsingleton.elim j 0, hT']
  exact ⟨T', u, fun a => congrFun hu a, huniv⟩

end Tensor

end SatakeTheory.ActionTupleSanity
