/-
Tests for the skein category modulo negligible morphisms.
-/
import Canon.SkeinStructure.NegligibleSkein
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.Homfly.SUNSkein.PointValues
import Canon.Lemmas.Homfly.SUNSkein.PurifiedPoint
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.Homfly.SkeinCategory.HeckeSurjective
import Canon.Lemmas.Homfly.SkeinCategory.PartialTrace
import Canon.Lemmas.SkeinStructure.NegligibleSkein.ColumnIdempotent
import Canon.Lemmas.SkeinStructure.NegligibleSkein.ColumnUnit
import Canon.Lemmas.SkeinStructure.NegligibleSkein.SmallAntisymmetriser
import Canon.Lemmas.TensorCat.SubcategoryModular
import Canon.Lemmas.Tangle.Ribbon.SignedCount
import Canon.Lemmas.TensorCat.NegligibleCompletion
import Canon.Lemmas.TensorCat.NegligibleKernel
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.Pivotal.Ribbon
import Canon.TensorCat.Semisimplification
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests: the category `H^{(N,K,a)}`

* The morphisms are those of the purified skein category: a morphism of the completion dies
  exactly when all its quantum traces vanish; the ideal is the negligible ideal of the library.
* The objects: the Young idempotents of the labels exist at the parameters of the sources.  The
  point and all words are objects for `N + K ≥ 2`; for `N + K ≤ 1` only the unit object is, so that the
  point is then not an object, and neither is the zero idempotent of the unit object.
* At the upward point: the crossing relation, the twist `a sᴺ` and the dimension `[N]`.
* At the parameters of the sources the unit object is not zero.
* At `N = 2` the column `1^N` has dimension `1` and framing coefficient `(a² s)²`; for every
  `N ≥ 2`, at the parameters of the sources with `aᴺ s = 1`, it is invertible, of dimension `1`,
  with trivial twist and transparent.
* For every `N` the column is the image of `g_N` in the row of `N` upward points, and it has no
  non-zero morphism to a word of another signed count.
* No coupons: a row of upward points has no morphism to the unit object.
* The negligible morphisms are really divided out: where all tangles can be given the value `1`,
  as at `N = 3`, `K = 1` (`s ^ 4 = -1`, `a = -s`), the crossing becomes the identity.
-/

noncomputable section

namespace SkeinStructure.NegligibleSkeinCategory.Test

open CategoryTheory MonoidalCategory TangleB Homfly

universe w

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory

variable {k : Type w} [Field k] (N : ℕ) (a s : kˣ)

/-- The skein category that is completed. -/
abbrev skein : LinearMonoidalCat.{w, w, 0} k := baseSkein k N a s

/-- A sign word in the completion. -/
abbrev cword (u : List Bool) : completedSkein k N a s :=
  TensorCat.idempotentCompletion.mk (word k N a s u) (𝟙 _) (Category.id_comp _)

/-- The upward point. -/
abbrev point : purifiedSkein k N a s := (proj k N a s).obj (cword N a s [false])

/-- A morphism of the completion dies exactly when all its traces against morphisms in the
opposite direction vanish. -/
theorem proj_map_eq_zero_iff {P Q : completedSkein k N a s} (f : P ⟶ Q) :
    (proj k N a s).map f = 0 ↔
      ∀ g : Q ⟶ P, TensorCat.ribbonTrace (completedTwist k N a s) (f ≫ g) = 0 :=
  (negligibleSkeinIdeal k N a s).quotientFunctor_map_eq_zero_iff f

/-- A trace in the completion vanishes exactly when that of the underlying morphism does. -/
theorem ribbonTrace_completed_eq_zero_iff {P : completedSkein k N a s} (u : P ⟶ P) :
    TensorCat.ribbonTrace (completedTwist k N a s) u = 0 ↔
      TensorCat.ribbonTrace (Homfly.SkeinCategory.twist a (s ^ N)⁻¹ _ _)
        (Idempotents.Karoubi.Hom.f u) = 0 := by
  let T : skein N a s ⥤ completedSkein k N a s := Idempotents.toKaroubi _
  let _ : T.Braided := Idempotents.Karoubi.toKaroubiBraided
  have hT : TensorCat.PreservesTwist T (Homfly.SkeinCategory.twist a (s ^ N)⁻¹ _ _)
      (completedTwist k N a s) :=
    fun _ => Idempotents.Karoubi.Hom.ext (Category.id_comp _).symm
  let i : P ⟶ T.obj P.X := ⟨P.p, show P.p ≫ P.p ≫ 𝟙 P.X = P.p by rw [Category.comp_id, P.idem]⟩
  let r : T.obj P.X ⟶ P := ⟨P.p, show 𝟙 P.X ≫ P.p ≫ P.p = P.p by rw [Category.id_comp, P.idem]⟩
  have hir : i ≫ r = 𝟙 P := Idempotents.Karoubi.Hom.ext P.idem
  have h1 : TensorCat.ribbonTrace (completedTwist k N a s) u =
      TensorCat.ribbonTrace (completedTwist k N a s) (T.map u.f) := by
    conv_lhs => rw [← Category.comp_id u, ← hir, ← Category.assoc]
    rw [TensorCat.ribbonTrace_comm]
    refine congrArg _ (Idempotents.Karoubi.Hom.ext ?_)
    exact (congrArg (P.p ≫ ·) (Idempotents.Karoubi.comp_p u)).trans (Idempotents.Karoubi.p_comp u)
  rw [h1, TensorCat.ribbonTrace_map T hT]
  refine ⟨fun h => ?_, fun h => by
    rw [h, show T.map (0 : 𝟙_ (skein N a s) ⟶ 𝟙_ (skein N a s)) = 0 from
      Idempotents.Karoubi.Hom.ext rfl, Limits.zero_comp, Limits.comp_zero]⟩
  suffices hz : T.map (TensorCat.ribbonTrace (Homfly.SkeinCategory.twist a (s ^ N)⁻¹ _ _) u.f) = 0
    from congrArg Idempotents.Karoubi.Hom.f hz
  refine (cancel_epi (Functor.LaxMonoidal.ε T)).1 ?_
  refine (cancel_mono (Functor.OplaxMonoidal.η T)).1 ?_
  rw [Category.assoc, h, Limits.comp_zero, Limits.zero_comp]

/-- Between words cut down by idempotents `p` and `q`, as the labelled objects of the source are,
a morphism `f = p f q` dies exactly when `f ≫ g` has trace zero in the skein category for every
`g` in the opposite direction: the morphisms are those of the source. -/
theorem proj_map_eq_zero_iff_of_word {u w : List Bool} (p : word k N a s u ⟶ word k N a s u)
    (hp : p ≫ p = p) (q : word k N a s w ⟶ word k N a s w) (hq : q ≫ q = q)
    (f : word k N a s u ⟶ word k N a s w) (hf : p ≫ f ≫ q = f) :
    (proj k N a s).map (⟨f, hf⟩ : (TensorCat.idempotentCompletion.mk _ p hp : completedSkein k N a s) ⟶
        TensorCat.idempotentCompletion.mk _ q hq) = 0 ↔
      ∀ g : word k N a s w ⟶ word k N a s u,
        TensorCat.ribbonTrace (Homfly.SkeinCategory.twist a (s ^ N)⁻¹ _ _) (f ≫ g) = 0 := by
  refine (proj_map_eq_zero_iff N a s _).trans ?_
  refine ⟨fun h g => ?_, fun h g => (ribbonTrace_completed_eq_zero_iff N a s _).2 (h g.f)⟩
  have h' := (ribbonTrace_completed_eq_zero_iff N a s _).1
    (h ⟨q ≫ g ≫ p, show q ≫ (q ≫ g ≫ p) ≫ p = q ≫ g ≫ p by
      simp only [Category.assoc, hp, reassoc_of% hq]⟩)
  refine Eq.trans ?_ h'
  show _ = TensorCat.ribbonTrace _ (f ≫ q ≫ g ≫ p)
  have hfq : f ≫ q = f := by rw [← hf]; simp only [Category.assoc, hq]
  have hpf : p ≫ f = f := by rw [← hf]; simp only [reassoc_of% hp]
  rw [reassoc_of% hfq, ← Category.assoc, TensorCat.ribbonTrace_comm _ (f ≫ g) p, reassoc_of% hpf]

/-- Every object is a retract of a word of points: nothing but summands of those is added. -/
theorem exists_retract_word (X : purifiedSkein k N a s) :
    ∃ u, Nonempty (Retract X ((proj k N a s).obj (cword N a s u))) := by
  obtain ⟨P⟩ := X
  exact ⟨_, ⟨⟨(proj k N a s).map (⟨P.p, show P.p ≫ P.p ≫ 𝟙 P.X = P.p by
      rw [Category.comp_id, P.idem]⟩ : P ⟶ cword N a s _),
    (proj k N a s).map (⟨P.p, show 𝟙 P.X ≫ P.p ≫ P.p = P.p by
      rw [Category.id_comp, P.idem]⟩ : cword N a s _ ⟶ P),
    ((proj k N a s).map_comp _ _).symm.trans
      ((congrArg (proj k N a s).map (Idempotents.Karoubi.Hom.ext P.idem)).trans
        ((proj k N a s).map_id P))⟩⟩⟩

/-- The ideal divided out is the negligible ideal of the pivotal category of the twist. -/
theorem negligibleSkeinIdeal_eq_negligible :
    letI := TensorCat.twistPivotal _ (isRibbon_completedTwist k N a s).1
    TensorIdeal.negligible k (completedSkein k N a s) = negligibleSkeinIdeal k N a s := by
  let _ := TensorCat.twistPivotal _ (isRibbon_completedTwist k N a s).1
  refine TensorIdeal.negligible_eq_of_forall_mem_iff _ fun X Y f => ?_
  exact forall_congr' fun g => by
    rw [(isRibbon_completedTwist k N a s).ribbonTrace_eq_leftTrace_twistPivotal]

/-- The twist is a ribbon structure. -/
theorem isRibbon_purifiedTwist : TensorCat.IsRibbon (purifiedTwist k N a s) :=
  (isRibbon_completedTwist k N a s).quotient _

/-- The crossing relation of the upward point. -/
theorem crossing_point :
    (↑a⁻¹ : k) • (β_ (point N a s) (point N a s)).hom -
        (a : k) • (β_ (point N a s) (point N a s)).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (point N a s ⊗ point N a s) := by
  let P := cword N a s [false]
  have h : (↑a⁻¹ : k) • (β_ P P).hom - (a : k) • (β_ P P).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (P ⊗ P) := by
    let X : skein N a s := Homfly.SkeinCategory.obj a _ _ _ [false]
    have h0 := Homfly.SkeinCategory.crossing_point a (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k))
      (QuantumGroup.qInt s N)
    refine Idempotents.Karoubi.Hom.ext ?_
    have hh : Idempotents.Karoubi.Hom.f (β_ P P).hom = (𝟙 X ⊗ₘ 𝟙 X) ≫ (β_ X X).hom := rfl
    have hi : Idempotents.Karoubi.Hom.f (β_ P P).inv = (𝟙 X ⊗ₘ 𝟙 X) ≫ (β_ X X).inv := rfl
    have h1 : Idempotents.Karoubi.Hom.f (𝟙 (P ⊗ P)) = (𝟙 X ⊗ₘ 𝟙 X) := rfl
    refine Eq.trans (congrArg₂ (fun u v => u + -v) (congrArg ((↑a⁻¹ : k) • ·) hh)
      (congrArg ((a : k) • ·) hi))
      (Eq.trans ?_ (congrArg (((s : k) - (↑s⁻¹ : k)) • ·) h1.symm))
    simp only [id_tensorHom_id, Category.id_comp]
    exact (sub_eq_add_neg _ _).symm.trans h0
  have h1 := congrArg (negligibleSkeinIdeal k N a s).quotientFunctor.map h
  simp only [Functor.map_sub, CategoryTheory.Functor.map_smul,
    CategoryTheory.Functor.map_id] at h1
  exact h1

/-- The twist of the upward point is `a sᴺ`: the value of a positive kink. -/
theorem purifiedTwist_point :
    let P : purifiedSkein k N a s := (proj k N a s).obj
      (TensorCat.idempotentCompletion.mk (word k N a s [false]) (𝟙 _) (Category.id_comp _))
    (purifiedTwist k N a s).hom.app P = ((a : k) * (s : k) ^ N) • 𝟙 P := by
  intro P
  have h : (completedTwist k N a s).hom.app (cword N a s [false]) =
      ((a : k) * (s : k) ^ N) • 𝟙 (cword N a s [false]) := by
    have h0 := Homfly.SkeinCategory.map_kink a (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k))
      (QuantumGroup.qInt s N)
    rw [inv_inv, Units.val_pow_eq_pow_val] at h0
    exact Idempotents.Karoubi.Hom.ext ((Category.id_comp _).trans h0)
  exact (congrArg (negligibleSkeinIdeal k N a s).quotientFunctor.map h).trans
    ((CategoryTheory.Functor.map_smul _ _ _).trans
      (congrArg (_ • ·) (CategoryTheory.Functor.map_id _ _)))

/-- In the category the twist of the point is `a sᴺ`. -/
theorem twist_point {K : ℕ} (hP : labelledObjects k N a s K (point N a s)) :
    let X : NegligibleSkeinCategory k N a s K := ⟨point N a s, hP⟩
    (twist a s).hom.app X = ((a : k) * (s : k) ^ N) • 𝟙 X :=
  (labelledObjects k N a s K).hom_ext (purifiedTwist_point N a s)

/-- The dimension of the upward point is `[N]`, before negligible morphisms are divided out. -/
theorem ribbonDim_word :
    TensorCat.ribbonDim (Homfly.SkeinCategory.twist a (s ^ N)⁻¹ _ _) (word k N a s [false]) =
      QuantumGroup.qInt s N • 𝟙 (𝟙_ (skein N a s)) := by
  let F := Homfly.SkeinCategory.tangleFunctor a (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k))
    (QuantumGroup.qInt s N)
  have h := TensorCat.ribbonDim_map F (θ := FT.twist)
    (θ' := Homfly.SkeinCategory.twist a (s ^ N)⁻¹ _ _) (fun _ => rfl) (FT.of [false])
  rw [← Homfly.circle_eq_ribbonDim] at h
  refine h.trans ?_
  rw [Homfly.SkeinCategory.map_circle]
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  exact congrArg (_ • ·) (Functor.Monoidal.ε_η F)

/-- The dimension of the upward point is `[N]`. -/
theorem ribbonDim_point :
    TensorCat.ribbonDim (purifiedTwist k N a s) (point N a s) =
      QuantumGroup.qInt s N • 𝟙 (𝟙_ (purifiedSkein k N a s)) :=
  TensorCat.ribbonDim_quotientCompletion _ _ _ _ (ribbonDim_word N a s)

/-- For `N = 2` the antisymmetriser is `c (1 - a⁻¹ s⁻¹ σ)` with `c = s / [2]`; it is an
idempotent, the column is its image, and the full turn of two strands acts on it by `a² s⁻²`. -/
theorem antisymmetriser_two (h2 : QuantumGroup.qInt s (2 : ℕ) ≠ 0) :
    let W : skein (k := k) 2 a s := word k 2 a s [false]
    let σ := (BraidRep.braidFirst W (𝟙_ _)).hom
    let c : k := (s : k) / ((s : k) + (↑s⁻¹ : k))
    let g : BraidRep.tensorPow W 2 ⟶ BraidRep.tensorPow W 2 := Homfly.antisymmetriser a s W 2
    g = c • 𝟙 _ + (c * -(↑(a * s)⁻¹ : k)) • σ ∧
    g ≫ σ ≫ σ = ((a : k) ^ 2 * ((↑s⁻¹ : k)) ^ 2) • g ∧
    ∃ hp : g ≫ g = g, antisymmetriserImage k 2 a s 2 =
      (proj k 2 a s).obj (TensorCat.idempotentCompletion.mk _ g hp) := by
  let W : skein (k := k) 2 a s := word k 2 a s [false]
  let σ := (BraidRep.braidFirst W (𝟙_ _)).hom
  let c : k := (s : k) / ((s : k) + (↑s⁻¹ : k))
  let d : k := -(↑(a * s)⁻¹ : k)
  let g : W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s)) ⟶ W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s)) :=
    Homfly.antisymmetriser a s W 2
  have hq : (s : k) + (↑s⁻¹ : k) ≠ 0 := by
    refine fun e => h2 (Eq.trans ?_ e)
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl]
    simp [QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have ha0 : (a : k) ≠ 0 := a.ne_zero
  have hq' : (s : k) + (s : k)⁻¹ ≠ 0 := by rwa [← Units.val_inv_eq_inv_val]
  have hq2 : (s : k) ^ 2 + 1 ≠ 0 := fun e => hq' (by field_simp; linear_combination e)
  have hg : g = c • 𝟙 _ + (c * d) • σ := by
    change Homfly.antisymmetriser a s W 2 = _
    unfold Homfly.antisymmetriser
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide,
      Finset.sum_pair (by decide), map_add,
      show braidSumEnd k W 2 = MonoidAlgebra.lift k _ _ (braidEnd W 2) from rfl,
      MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, Garside.Perm.invCount_one,
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, smul_add, smul_smul,
      smul_smul, pow_zero, pow_one, mul_one,
      show (QuantumGroup.qFactorial s 2)⁻¹ * (s : k) ^ Nat.choose 2 2 = c by
        simp [c, QuantumGroup.qFactorial, Finset.prod_range_succ, QuantumGroup.qInt,
          Finset.sum_range_succ, div_eq_mul_inv, mul_comm]]
    refine congrArg₂ (fun u v => c • u + (c * d) • v) ?_ ?_
    · show (BraidRep.rep W 2 (Hecke.positivePermBraid 1)).hom = _
      rw [Hecke.positivePermBraid, Garside.Perm.permBraid_one (Braid.braidRel_σ 1), map_one]
      rfl
    · show (BraidRep.rep W 2 (Hecke.positivePermBraid (Equiv.swap 0 1))).hom = _
      rw [Hecke.positivePermBraid, show Equiv.swap (0 : Fin 2) 1 =
        Garside.Perm.adjSwap (0 : Fin 1) from rfl,
        Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1), BraidRep.rep_σ]
      rfl
  have hsq : σ ≫ σ = ((a : k) * ((s : k) - (↑s⁻¹ : k))) • σ + ((a : k) * a) • 𝟙 _ :=
    Homfly.braidFirst_sq a _ (Homfly.SkeinCategory.crossing_point a _ _ _) _
  have hp : g ≫ g = g := by
    rw [hg]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hsq, smul_add, smul_smul]
    match_scalars <;> simp [c, d, Units.val_inv_eq_inv_val]
    all_goals field_simp
    all_goals ring
  have hσ : g ≫ σ ≫ σ = ((a : k) ^ 2 * ((↑s⁻¹ : k)) ^ 2) • g := by
    rw [hg, hsq]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hsq, smul_add, smul_smul]
    match_scalars <;> simp [c, d, Units.val_inv_eq_inv_val]
    all_goals field_simp
    all_goals ring
  exact ⟨hg, hσ, hp, congrArg (proj k 2 a s).obj (dif_pos hp)⟩

/-- For `N = 2` the column `1^N` has dimension `1`. -/
theorem ribbonDim_antisymmetriserImage_two (h2 : QuantumGroup.qInt s (2 : ℕ) ≠ 0) :
    TensorCat.ribbonDim (purifiedTwist k 2 a s) (antisymmetriserImage k 2 a s 2) =
      𝟙 (𝟙_ (purifiedSkein k 2 a s)) := by
  let W : skein (k := k) 2 a s := word k 2 a s [false]
  let θ := Homfly.SkeinCategory.twist a (s ^ 2)⁻¹ ((s : k) - (↑s⁻¹ : k))
    (QuantumGroup.qInt s (2 : ℕ))
  have hR : TensorCat.IsRibbon θ := Homfly.SkeinCategory.isRibbon_skeinTwist _ _ _ _
  let σ := (BraidRep.braidFirst W (𝟙_ _)).hom
  let c : k := (s : k) / ((s : k) + (↑s⁻¹ : k))
  let d : k := -(↑(a * s)⁻¹ : k)
  let g : W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s)) ⟶ W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s)) :=
    Homfly.antisymmetriser a s W 2
  have hq : (s : k) + (↑s⁻¹ : k) ≠ 0 := by
    refine fun e => h2 (Eq.trans ?_ e)
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl]
    simp [QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have ha0 : (a : k) ≠ 0 := a.ne_zero
  have hq' : (s : k) + (s : k)⁻¹ ≠ 0 := by rwa [← Units.val_inv_eq_inv_val]
  have hq2 : (s : k) ^ 2 + 1 ≠ 0 := fun e => hq' (by field_simp; linear_combination e)
  obtain ⟨hg, -, hp, hc⟩ :
      g = c • 𝟙 _ + (c * d) • σ ∧ _ ∧ ∃ hp : g ≫ g = g, antisymmetriserImage k 2 a s 2 =
        (proj k 2 a s).obj (TensorCat.idempotentCompletion.mk _ g hp) :=
    antisymmetriser_two a s h2
  have hi : TensorCat.ribbonTrace θ (𝟙 (W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s)))) =
      (QuantumGroup.qInt s (2 : ℕ) ^ 2) • 𝟙 (𝟙_ (skein (k := k) 2 a s)) := by
    refine (TensorCat.ribbonDim_eq_of_iso θ (whiskerLeftIso W (ρ_ W))).trans ?_
    rw [TensorCat.ribbonDim_tensor hR.1 W W, ribbonDim_word, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, smul_smul, ← sq]
  have hb : TensorCat.ribbonTrace θ σ =
      ((a : k) * (s : k) ^ 2 * QuantumGroup.qInt s (2 : ℕ)) •
        𝟙 (𝟙_ (skein (k := k) 2 a s)) := by
    let e : W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s)) ≅ W ⊗ W := whiskerLeftIso W (ρ_ W)
    have h : e.inv ≫ σ ≫ e.hom = (β_ W W).hom := by
      rw [Iso.inv_comp_eq]
      simp only [σ, e, BraidRep.braidFirst_hom, whiskerLeftIso_hom]
      monoidal
    have hk : θ.hom.app W = ((a : k) * (s : k) ^ 2) • 𝟙 W := by
      have h0 := Homfly.SkeinCategory.map_kink a (s ^ 2)⁻¹ ((s : k) - (↑s⁻¹ : k))
        (QuantumGroup.qInt s (2 : ℕ))
      rwa [inv_inv, Units.val_pow_eq_pow_val] at h0
    rw [← TensorCat.ribbonTrace_conj θ e, h, ReshetikhinTuraev.ribbonTrace_braiding_self θ hR.1 W,
      hk, TensorCat.ribbonTrace_smul]
    exact (congrArg (_ • ·) (ribbonDim_word 2 a s)).trans (smul_smul _ _ _)
  have htr : TensorCat.ribbonTrace θ g = (1 : k) • 𝟙 (𝟙_ (skein (k := k) 2 a s)) := by
    rw [hg]
    rw [TensorCat.ribbonTrace_add, TensorCat.ribbonTrace_smul, TensorCat.ribbonTrace_smul, hi, hb,
      smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl]
    simp [c, d, QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl,
      Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [hc]
  exact (TensorCat.ribbonDim_quotientCompletion_idem _ _ _ g hp 1 htr).trans (one_smul k _)

/-- For `N = 2` the framing coefficient of the column is `(a² s)²`. -/
theorem twist_antisymmetriserImage_two (h2 : QuantumGroup.qInt s (2 : ℕ) ≠ 0) :
    (purifiedTwist k 2 a s).hom.app (antisymmetriserImage k 2 a s 2) =
      ((a : k) ^ 2 * (s : k)) ^ 2 • 𝟙 (antisymmetriserImage k 2 a s 2) := by
  obtain ⟨-, hσ, hp, hc⟩ := antisymmetriser_two a s h2
  let W : skein (k := k) 2 a s := word k 2 a s [false]
  let θ := Homfly.SkeinCategory.twist a (s ^ 2)⁻¹ ((s : k) - (↑s⁻¹ : k))
    (QuantumGroup.qInt s (2 : ℕ))
  have hR : TensorCat.IsRibbon θ := Homfly.SkeinCategory.isRibbon_skeinTwist _ _ _ _
  let σ := (BraidRep.braidFirst W (𝟙_ _)).hom
  let g : BraidRep.tensorPow W 2 ⟶ BraidRep.tensorPow W 2 := Homfly.antisymmetriser a s W 2
  let e : W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s)) ≅ W ⊗ W := whiskerLeftIso W (ρ_ W)
  have hk : θ.hom.app W = ((a : k) * (s : k) ^ 2) • 𝟙 W := by
    have h0 := Homfly.SkeinCategory.map_kink a (s ^ 2)⁻¹ ((s : k) - (↑s⁻¹ : k))
      (QuantumGroup.qInt s (2 : ℕ))
    rwa [inv_inv, Units.val_pow_eq_pow_val] at h0
  have hb : e.inv ≫ σ ≫ e.hom = (β_ W W).hom := by
    rw [Iso.inv_comp_eq]
    simp only [σ, e, BraidRep.braidFirst_hom, whiskerLeftIso_hom]
    monoidal
  have ht : θ.hom.app (W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s))) =
      ((a : k) * (s : k) ^ 2) ^ 2 • (σ ≫ σ) := by
    have hn : e.hom ≫ θ.hom.app (W ⊗ W) = θ.hom.app (W ⊗ (W ⊗ _)) ≫ e.hom :=
      θ.hom.naturality e.hom
    rw [← cancel_mono e.hom, ← hn, hR.1 W W, hk, ← hb]
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc, smul_smul, ← sq]
  have hA : g ≫ θ.hom.app (W ⊗ (W ⊗ 𝟙_ (skein (k := k) 2 a s))) =
      ((a : k) ^ 2 * (s : k)) ^ 2 • g := by
    refine (congrArg (g ≫ ·) ht).trans ((Linear.comp_smul _ _ _ _ _ _).trans ?_)
    refine ((congrArg (_ • ·) hσ).trans (smul_smul _ _ _)).trans ?_
    congr 1
    rw [Units.val_inv_eq_inv_val]
    field_simp
  have h : (completedTwist k 2 a s).hom.app (TensorCat.idempotentCompletion.mk _ g hp) =
      ((a : k) ^ 2 * (s : k)) ^ 2 • 𝟙 _ := Idempotents.Karoubi.Hom.ext hA
  rw [hc]
  exact (congrArg (negligibleSkeinIdeal k 2 a s).quotientFunctor.map h).trans
    ((CategoryTheory.Functor.map_smul _ _ _).trans
      (congrArg (_ • ·) (CategoryTheory.Functor.map_id _ _)))

/-- The category is the semisimplification of the completed skein category. -/
theorem eq_semisimplification :
    letI := TensorCat.twistPivotal _ (isRibbon_completedTwist k N a s).1
    purifiedSkein k N a s = TensorCat.Semisimplification k (completedSkein k N a s) :=
  (congrArg TensorIdeal.Quotient (negligibleSkeinIdeal_eq_negligible N a s)).symm

/-- A row of upward points, as a tensor power in the completion. -/
abbrev crow (n : ℕ) : completedSkein k N a s :=
  TensorCat.idempotentCompletion.mk (BraidRep.tensorPow (word k N a s [false]) n) (𝟙 _)
    (Category.id_comp _)

/-- The column is a retract of the row of `N` upward points, and where the antisymmetriser is
idempotent the projection of the row onto it is the class of the antisymmetriser. -/
theorem exists_retract_row :
    ∃ R : Retract (antisymmetriserImage k N a s N) ((proj k N a s).obj (crow N a s N)),
      Homfly.antisymmetriser a s (word k N a s [false]) N ≫
          Homfly.antisymmetriser a s (word k N a s [false]) N =
        Homfly.antisymmetriser a s (word k N a s [false]) N →
      R.r ≫ R.i = (proj k N a s).map (⟨Homfly.antisymmetriser a s (word k N a s [false]) N,
        (Category.id_comp _).trans (Category.comp_id _)⟩ :
          crow N a s N ⟶ crow N a s N) := by
  let W := word k N a s [false]
  let g : BraidRep.tensorPow W N ⟶ BraidRep.tensorPow W N := Homfly.antisymmetriser a s W N
  have key : ∀ (p : BraidRep.tensorPow W N ⟶ BraidRep.tensorPow W N) (hp : p ≫ p = p)
      (C : purifiedSkein k N a s),
      C = (proj k N a s).obj (TensorCat.idempotentCompletion.mk _ p hp) →
      ∃ R : Retract C ((proj k N a s).obj (crow N a s N)),
        R.r ≫ R.i = (proj k N a s).map (⟨p,
          show 𝟙 _ ≫ p ≫ 𝟙 _ = p by rw [Category.id_comp, Category.comp_id]⟩ :
            crow N a s N ⟶ crow N a s N) := by
    rintro p hp C rfl
    let P : completedSkein k N a s := TensorCat.idempotentCompletion.mk _ p hp
    let i : P ⟶ crow N a s N := ⟨p, show p ≫ p ≫ 𝟙 _ = p by rw [Category.comp_id, hp]⟩
    let r : crow N a s N ⟶ P := ⟨p, show 𝟙 _ ≫ p ≫ p = p by rw [Category.id_comp, hp]⟩
    exact ⟨Retract.map (⟨i, r, Idempotents.Karoubi.Hom.ext hp⟩ : Retract P (crow N a s N))
      (proj k N a s), ((proj k N a s).map_comp _ _).symm.trans
        (congrArg (proj k N a s).map (Idempotents.Karoubi.Hom.ext hp))⟩
  by_cases h : g ≫ g = g
  · obtain ⟨R, hR⟩ := key g h (antisymmetriserImage k N a s N) (congrArg (proj k N a s).obj (dif_pos h))
    exact ⟨R, fun _ => hR⟩
  · obtain ⟨R, -⟩ := key 0 Limits.zero_comp (antisymmetriserImage k N a s N) (congrArg (proj k N a s).obj (dif_neg h))
    exact ⟨R, fun hg => absurd hg h⟩

/-- The row of `n` upward points is the word of `n` upward points. -/
theorem tensorPow_word : ∀ n : ℕ, BraidRep.tensorPow (word k N a s [false]) n =
    word k N a s (List.replicate n false)
  | 0 => rfl
  | n + 1 => by
    show word k N a s [false] ⊗ BraidRep.tensorPow (word k N a s [false]) n = _
    rw [tensorPow_word n]
    rfl

/-- The column has no non-zero morphism to a word of another signed count: it is neither the
unit object, nor a column of downward points, nor one of another number of cells. -/
theorem column_hom_eq_zero {K : ℕ} (hK : 1 ≤ K) (u : List Bool)
    (hu : TangleB.signedCount (List.replicate N false) ≠ TangleB.signedCount u)
    (f : (forget a s).obj (column (N := N) a s hK) ⟶ (proj k N a s).obj (cword N a s u)) :
    f = 0 := by
  change antisymmetriserImage k N a s N ⟶ _ at f
  change f = (0 : antisymmetriserImage k N a s N ⟶ (proj k N a s).obj (cword N a s u))
  obtain ⟨R, -⟩ := exists_retract_row N a s
  have h0 : ∀ X : baseSkein k N a s, X = word k N a s (List.replicate N false) →
      ∀ h : X ⟶ word k N a s u, h = 0 := by
    rintro X rfl h
    have hspan := Homfly.SkeinCategory.mem_span_map a (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k))
      (QuantumGroup.qInt s N) (a := FT.of (List.replicate N false)) (b := FT.of u) h
    have hT : IsEmpty (FT.of (List.replicate N false) ⟶ FT.of u) :=
      ⟨fun T => hu (TangleB.FramedHom.signedCount_eq T)⟩
    rw [Set.range_eq_empty, Submodule.span_empty] at hspan
    exact (Submodule.mem_bot k).1 hspan
  obtain ⟨g, hg⟩ := (negligibleSkeinIdeal k N a s).quotientFunctor_map_surjective
    (crow N a s N) (cword N a s u) (R.r ≫ f)
  have hg0 : g = 0 :=
    Idempotents.Karoubi.Hom.ext (h0 _ (tensorPow_word N a s N) (Idempotents.Karoubi.Hom.f g))
  rw [hg0, Functor.map_zero] at hg
  calc f = R.i ≫ R.r ≫ f := (R.retract_assoc f).symm
    _ = 0 := (congrArg (R.i ≫ ·) hg.symm).trans Limits.comp_zero

/-- At the parameters of the sources, `s` a primitive `2(N+K)`-th root of unity, the
antisymmetriser is idempotent, so that the column is its image. -/
theorem antisymmetriser_comp_self_source {N K : ℕ} (hK : 1 ≤ K) (a : ℂˣ) {s : ℂˣ}
    (hs : IsPrimitiveRoot s (2 * (N + K))) :
    Homfly.antisymmetriser a s (word ℂ N a s [false]) N ≫
        Homfly.antisymmetriser a s (word ℂ N a s [false]) N =
      Homfly.antisymmetriser a s (word ℂ N a s [false]) N := by
  refine SkeinStructure.NegligibleSkein.antisymmetriser_comp_self ?_
  rw [← (hs.pow (by omega) rfl).eq_orderOf]
  omega

/-- The endomorphisms of the empty word are scalars. -/
theorem exists_smul_id_unit (f : 𝟙_ (skein N a s) ⟶ 𝟙_ (skein N a s)) :
    ∃ c : k, c • 𝟙 (𝟙_ (skein N a s)) = f := by
  let F := Homfly.SkeinCategory.tangleFunctor a (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k))
    (QuantumGroup.qInt s N)
  have hspan : f ∈ Submodule.span k ({𝟙 (𝟙_ (skein N a s))} : Set _) := by
    refine (Submodule.span_le.2 ?_) (Homfly.SkeinCategory.mem_span_map a _ _ _ (a := FT.of [])
      (b := FT.of []) f)
    rintro _ ⟨T, rfl⟩
    refine (Submodule.span_le.2 ?_) (Homfly.map_mem_span_braid F
      (Homfly.SkeinCategory.map_crossing a _ _ _) (Homfly.SkeinCategory.map_kink a _ _ _)
      (Homfly.SkeinCategory.map_circle a _ _ _) 0 T)
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span (F.map_id _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hspan
  exact ⟨c, hc⟩

/-- If the empty tangle is not zero, neither is the unit object. -/
theorem id_unit_ne_zero (h : 𝟙 (𝟙_ (skein N a s)) ≠ 0) :
    𝟙 (𝟙_ (purifiedSkein k N a s)) ≠ 0 := by
  intro e
  have h1 := (proj_map_eq_zero_iff N a s (𝟙 (𝟙_ (completedSkein k N a s)))).1
    (((negligibleSkeinIdeal k N a s).quotientFunctor.map_id _).trans e) (𝟙 _)
  rw [Category.comp_id] at h1
  have h2 := TensorCat.ribbonDim_unit (completedTwist k N a s)
    (isRibbon_completedTwist k N a s).1.app_unit
  exact h (congrArg Idempotents.Karoubi.Hom.f (h2.symm.trans h1))

/-- At the parameters of the sources the unit object is not zero. -/
theorem id_unit_ne_zero_source {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {a s : ℂˣ}
    (has : a ^ N = s⁻¹) (ha : IsPrimitiveRoot a (2 * N * (N + K))) :
    𝟙 (𝟙_ (purifiedSkein ℂ N a s)) ≠ 0 := by
  obtain ⟨G, iG, iA, iL, -, -⟩ := Homfly.SkeinCategory.exists_evaluationFunctor
    (D := Homfly.CouponSkeinCategory ℂ N a s) (x := a) (v := (s ^ N)⁻¹)
    (z := (s : ℂ) - (↑s⁻¹ : ℂ)) (δ := QuantumGroup.qInt s N)
    (Homfly.CouponSkeinCategory.isRibbon_twist a s)
    (Homfly.CouponSkeinCategory.braiding_point a s)
    (by rw [inv_inv, Units.val_pow_eq_pow_val]
        exact Homfly.CouponSkeinCategory.twist_point a s)
    (Homfly.CouponSkeinCategory.ribbonDim_point a s)
  refine id_unit_ne_zero N a s fun e => Homfly.CouponSkeinCategory.id_unit_ne_zero hN hK has ha ?_
  rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (Functor.LaxMonoidal.ε G), ← G.map_id, e,
    G.map_zero, Limits.comp_zero, Limits.zero_comp]

/-- There are no coupons: a row of upward points has no morphism to the unit object but zero. -/
theorem hom_unit_eq_zero (n : ℕ) (hn : n ≠ 0)
    (f : (proj k N a s).obj (cword N a s (List.replicate n false)) ⟶
      𝟙_ (purifiedSkein k N a s)) : f = 0 := by
  obtain ⟨g, rfl⟩ := (negligibleSkeinIdeal k N a s).quotientFunctor_map_surjective
    (cword N a s (List.replicate n false)) (𝟙_ (completedSkein k N a s)) f
  suffices g = 0 by rw [this]; exact (negligibleSkeinIdeal k N a s).quotientFunctor.map_zero _ _
  refine Idempotents.Karoubi.Hom.ext ?_
  have hspan := Homfly.SkeinCategory.mem_span_map a (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k))
    (QuantumGroup.qInt s N) (a := FT.of (List.replicate n false)) (b := FT.of [])
    (Idempotents.Karoubi.Hom.f g)
  have hT : IsEmpty (FT.of (List.replicate n false) ⟶ FT.of []) := by
    refine ⟨fun T => hn ?_⟩
    have h : TangleB.signedCount (List.replicate n false) = TangleB.signedCount [] :=
      TangleB.FramedHom.signedCount_eq T
    simpa [TangleB.signedCount, List.count_replicate] using h
  rw [Set.range_eq_empty, Submodule.span_empty] at hspan
  exact (Submodule.mem_bot k).1 hspan

/-- Where the three relations hold for the value `1` of every tangle there is a braided functor to
vector spaces which sends the upward point to the ground field. -/
theorem exists_unitFunctor (hv : a * s ^ N = 1)
    (hz : (↑a⁻¹ : k) - a = (s : k) - (↑s⁻¹ : k)) (hδ : QuantumGroup.qInt s N = 1) :
    ∃ (G : skein N a s ⥤ FGModuleCat.{w} k) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k),
      TensorCat.PreservesTwist G (Homfly.SkeinCategory.twist a (s ^ N)⁻¹ _ _) (Iso.refl _) ∧
      Nonempty (G.obj (Homfly.SkeinCategory.obj a _ _ _ [false]) ≅ 𝟙_ (FGModuleCat.{w} k)) := by
  let D := FGModuleCat.{w} k
  exact Homfly.SkeinCategory.exists_evaluationFunctor
    (D := D) (X := 𝟙_ D) (x := a) (v := (s ^ N)⁻¹) (z := (s : k) - (↑s⁻¹ : k))
    (δ := QuantumGroup.qInt s N) TensorCat.isRibbon_refl_of_symmetric
    (by
      have hb : (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 _ := by
        rw [braiding_tensorUnit_left, ← unitors_inv_equal, Iso.hom_inv_id]
      have hb' : (β_ (𝟙_ D) (𝟙_ D)).inv = 𝟙 _ := by
        rw [← Category.id_comp (β_ (𝟙_ D) (𝟙_ D)).inv]
        conv_lhs => arg 1; rw [← hb]
        exact Iso.hom_inv_id _
      rw [hb, hb', ← sub_smul, hz])
    (by
      rw [inv_inv, ← Units.val_mul, hv, Units.val_one, one_smul]; rfl)
    (by rw [hδ, one_smul]; exact TensorCat.ribbonDim_unit _ rfl)

/-- For those parameters the empty tangle is not zero. -/
theorem id_skein_ne_zero (hv : a * s ^ N = 1)
    (hz : (↑a⁻¹ : k) - a = (s : k) - (↑s⁻¹ : k)) (hδ : QuantumGroup.qInt s N = 1) :
    𝟙 (𝟙_ (skein N a s)) ≠ 0 := by
  obtain ⟨G, iG, iA, iL, -, -⟩ := exists_unitFunctor N a s hv hz hδ
  intro h
  have h2 : 𝟙 (𝟙_ (FGModuleCat.{w} k)) = 0 := by
    rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (Functor.LaxMonoidal.ε G), ← G.map_id, h,
      G.map_zero, Limits.comp_zero, Limits.zero_comp]
  exact one_ne_zero (congrArg (fun φ : 𝟙_ (FGModuleCat.{w} k) ⟶ _ => φ.hom.hom (1 : k)) h2)

/-- Where the three relations hold for the value `1` of every tangle, the crossing and the
identity have the same class: their difference is negligible. -/
theorem braiding_point_eq_id (hv : a * s ^ N = 1)
    (hz : (↑a⁻¹ : k) - a = (s : k) - (↑s⁻¹ : k)) (hδ : QuantumGroup.qInt s N = 1) :
    (β_ (point N a s) (point N a s)).hom = 𝟙 _ := by
  let D := FGModuleCat.{w} k
  obtain ⟨G, iG, iA, iL, hG, ⟨e⟩⟩ := exists_unitFunctor N a s hv hz hδ
  have h1 : ∀ f : 𝟙_ (skein N a s) ⟶ 𝟙_ (skein N a s), G.map f = 0 → f = 0 := by
    intro f hf
    obtain ⟨c, rfl⟩ := exists_smul_id_unit N a s f
    rw [G.map_smul, G.map_id, smul_eq_zero] at hf
    rcases hf with rfl | h0
    · exact zero_smul _ _
    · have h2 : 𝟙 (𝟙_ D) = 0 := by
        rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (Functor.LaxMonoidal.ε G), h0,
          Limits.comp_zero, Limits.zero_comp]
      exact absurd (congrArg (fun φ : 𝟙_ D ⟶ 𝟙_ D => φ.hom.hom (1 : k)) h2) one_ne_zero
  let X : skein N a s := Homfly.SkeinCategory.obj a _ _ _ [false]
  have hX : G.map (β_ X X).hom = 𝟙 _ := by
    have hc : (β_ (G.obj X) (G.obj X)).hom = 𝟙 _ := by
      refine (cancel_mono (e.hom ⊗ₘ e.hom)).1 ?_
      rw [← BraidedCategory.braiding_naturality, Category.id_comp]
      rw [braiding_tensorUnit_left, ← unitors_inv_equal, Iso.hom_inv_id, Category.comp_id]
    refine (cancel_epi (Functor.LaxMonoidal.μ G X X)).1 ?_
    refine (Functor.LaxBraided.braided (F := G) X X).trans ?_
    rw [hc, Category.id_comp]
    exact (Category.comp_id _).symm
  let K := (Idempotents.functorExtension₂ (skein N a s) D).obj G
  have : K.Additive := { map_add := fun {_ _ f g} => Idempotents.Karoubi.hom_ext _ _ (G.map_add) }
  let _ : K.Braided := Idempotents.Karoubi.functorExtensionBraided G
  have hK : TensorCat.PreservesTwist K (completedTwist k N a s)
      (Idempotents.Karoubi.natIsoId (Iso.refl (𝟭 D))) := fun R => by
    refine Idempotents.Karoubi.Hom.ext ?_
    change G.map (R.p ≫ _) = G.map R.p ≫ _
    rw [G.map_comp, hG R.X]
    rfl
  have h1K : ∀ f : 𝟙_ (completedSkein k N a s) ⟶ 𝟙_ (completedSkein k N a s),
      K.map f = 0 → f = 0 := fun f hf =>
    Idempotents.Karoubi.hom_ext _ _ (h1 f.f (congrArg Idempotents.Karoubi.Hom.f hf))
  let P := cword N a s [false]
  have hf : K.map ((β_ P P).hom + -𝟙 _) = 0 := by
    refine Idempotents.Karoubi.hom_ext _ _ ?_
    change G.map ((𝟙 X ⊗ₘ 𝟙 X) ≫ (β_ X X).hom + -(𝟙 X ⊗ₘ 𝟙 X)) = 0
    rw [id_tensorHom_id, Category.id_comp, ← sub_eq_add_neg, G.map_sub, hX, G.map_id, sub_self]
  have h := (proj_map_eq_zero_iff N a s _).2
    (TensorCat.ribbonTrace_comp_eq_zero_of_map_eq_zero K hK h1K hf)
  refine eq_of_sub_eq_zero (Eq.trans ?_ h)
  refine Eq.trans ?_ ((negligibleSkeinIdeal k N a s).quotientFunctor.map_add).symm
  rw [sub_eq_add_neg]
  refine congrArg₂ (· + ·) rfl ?_
  exact ((negligibleSkeinIdeal k N a s).quotientFunctor.map_neg).symm.trans rfl |>.trans rfl

/-- At `N = 3`, `K = 1` with `a = -s`: the unit object is not zero, the point has dimension `1`
and is not zero, and its crossing is the identity. -/
theorem three_one (a s : ℂˣ) (hs : (s : ℂ) ^ 4 = -1) (ha : a = -s) :
    let P : purifiedSkein ℂ 3 a s := (proj ℂ 3 a s).obj
      (TensorCat.idempotentCompletion.mk (word ℂ 3 a s [false]) (𝟙 _) (Category.id_comp _))
    𝟙 (𝟙_ (purifiedSkein ℂ 3 a s)) ≠ 0 ∧ 𝟙 P ≠ 0 ∧
      (β_ P P).hom = 𝟙 _ ∧ a ^ 3 * s = 1 := by
  intro P
  subst ha
  have hs0 : (s : ℂ) ≠ 0 := s.ne_zero
  have hv : -s * s ^ 3 = 1 := Units.ext (by push_cast; linear_combination -hs)
  have hz : (↑(-s)⁻¹ : ℂ) - ((-s : ℂˣ) : ℂ) = (s : ℂ) - (↑s⁻¹ : ℂ) := by
    simp only [inv_neg, Units.val_neg]; ring
  have hδ : QuantumGroup.qInt s (3 : ℕ) = 1 := by
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl]
    simp [QuantumGroup.qInt, Finset.sum_range_succ,
      show Int.sign 3 = 1 from rfl]
    field_simp
    linear_combination hs
  have hu := id_unit_ne_zero 3 (-s) s (id_skein_ne_zero 3 (-s) s hv hz hδ)
  refine ⟨hu, fun h0 => hu ?_, braiding_point_eq_id 3 (-s) s hv hz hδ,
    Units.ext (by push_cast; linear_combination -hs)⟩
  have hd := ribbonDim_point 3 (-s) s
  rw [TensorCat.ribbonDim, h0, TensorCat.ribbonTrace_zero, hδ, one_smul] at hd
  exact hd.symm


/-- The morphisms are those of the purified completion. -/
theorem forget_map_bijective {K : ℕ} (X Y : NegligibleSkeinCategory k N a s K) :
    Function.Bijective ((forget (k := k) (N := N) (K := K) a s).map (X := X) (Y := Y)) :=
  ⟨fun _ _ h => (labelledObjects k N a s K).hom_ext h,
    fun f => ⟨(labelledObjects k N a s K).homMk f, rfl⟩⟩

/-- The twist of the category is a ribbon structure. -/
theorem isRibbon_twist {K : ℕ} :
    TensorCat.IsRibbon (twist (k := k) (N := N) (K := K) a s) :=
  TensorCat.isRibbon_restrictTwist (labelledObjects k N a s K) (purifiedTwist k N a s)
    (fun _ h => labelledObjects_dual k N a s h) (isRibbon_purifiedTwist N a s)

/-! ### The objects -/

/-- The labelled objects are closed under tensor products. -/
theorem labelledObjects_tensor {K : ℕ} {X Y : purifiedSkein k N a s}
    (hX : labelledObjects k N a s K X) (hY : labelledObjects k N a s K Y) :
    labelledObjects k N a s K (X ⊗ Y) :=
  (labelledObjects k N a s K).prop_tensor hX hY

/-- Objects of the completion over one word with equal idempotents are isomorphic. -/
def isoOfEq {X : baseSkein k N a s} {p q : X ⟶ X} (hp : p ≫ p = p) (hq : q ≫ q = q) (e : p = q) :
    (TensorCat.idempotentCompletion.mk X p hp : completedSkein k N a s) ≅
      TensorCat.idempotentCompletion.mk X q hq :=
  eqToIso (by subst e; rfl)

/-- No strand cut down by the antisymmetriser is the unit object. -/
theorem nonempty_antisymmetriserImage_zero_iso :
    Nonempty (antisymmetriserImage k N a s 0 ≅ 𝟙_ (purifiedSkein k N a s)) := by
  have h := NegligibleSkein.antisymmetriser_of_le_one (k := k) a s (word k N a s [false]) zero_le_one
  refine ⟨eqToIso ?_ ≪≫ (proj k N a s).mapIso (isoOfEq N a s (by rw [h]; exact Category.id_comp _)
    (Category.id_comp _) h)⟩
  exact congrArg (proj k N a s).obj (dif_pos (by rw [h]; exact Category.id_comp _))

/-- One strand cut down by the antisymmetriser is the upward point. -/
theorem nonempty_antisymmetriserImage_one_iso :
    Nonempty (antisymmetriserImage k N a s 1 ≅ point N a s) := by
  have h := NegligibleSkein.antisymmetriser_of_le_one (k := k) a s (word k N a s [false]) le_rfl
  refine ⟨eqToIso ?_ ≪≫ (proj k N a s).mapIso (isoOfEq N a s (by rw [h]; exact Category.id_comp _)
    (Category.id_comp _) h)⟩
  exact congrArg (proj k N a s).obj (dif_pos (by rw [h]; exact Category.id_comp _))

/-- For `N + K ≥ 2` the upward point is an object: the label of one cell. -/
theorem labelledObjects_point {K : ℕ} (h : 2 ≤ N + K) : labelledObjects k N a s K (point N a s) := by
  have hs : (List.replicate 1 1).SortedGE :=
    List.sortedGE_iff_pairwise.2 (List.pairwise_replicate.2 (Or.inr le_rfl))
  obtain ⟨h1, h2⟩ := NegligibleSkein.column_replicate 1 hs
  have hy := youngImage_of_column k N a s h1
  rw [h2] at hy
  obtain ⟨e⟩ := nonempty_antisymmetriserImage_one_iso N a s
  refine labelledObjects_of_iso k N a s ?_ e
  rw [← hy]
  refine labelledObjects_youngImage k N a s ?_
  have hr : (YoungDiagram.ofRowLens (List.replicate 1 1) hs).rowLen 0 ≤ 1 := by
    by_contra hlt
    have hm := YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hlt)
    rw [YoungDiagram.mem_iff_lt_colLen, h1] at hm
    omega
  have hc : (YoungDiagram.ofRowLens (List.replicate 1 1) hs).colLen 0 ≤ 1 := by
    have := congrArg Finset.card (Homfly.cells_of_column h1)
    rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range, h2] at this
    omega
  simp only [levelDiagrams, Set.mem_ofPred_eq]
  omega

/-- For `N + K ≥ 2` every word of upward and downward points is an object. -/
theorem labelledObjects_word {K : ℕ} (h : 2 ≤ N + K) :
    ∀ u : List Bool, labelledObjects k N a s K ((proj k N a s).obj (cword N a s u))
  | [] => (labelledObjects k N a s K).prop_unit
  | b :: u => by
    have hb : labelledObjects k N a s K ((proj k N a s).obj (cword N a s [b])) := by
      cases b
      · exact labelledObjects_point N a s h
      · refine labelledObjects_of_iso k N a s
          (labelledObjects_dual k N a s (labelledObjects_point N a s h)) ((proj k N a s).mapIso
          (isoOfEq N a s (X := word k N a s [true]) _ _ ?_))
        exact rightAdjointMate_id
    refine labelledObjects_of_iso k N a s
      (labelledObjects_tensor N a s hb (labelledObjects_word h u)) ((proj k N a s).mapIso
      (isoOfEq N a s (X := word k N a s (b :: u)) _ _ ?_))
    exact id_tensorHom_id _ _

/-- For `N + K ≤ 1` the only label is the empty diagram, so every object is the unit object. -/
theorem labelledObjects_iff_of_add_le_one {K : ℕ} (h : N + K ≤ 1) (X : purifiedSkein k N a s) :
    labelledObjects k N a s K X ↔ Nonempty (X ≅ 𝟙_ (purifiedSkein k N a s)) := by
  refine ⟨fun ⟨l, hl, ⟨e⟩⟩ => ?_,
    fun ⟨e⟩ => labelledObjects_of_iso k N a s (labelledObjects k N a s K).prop_unit e.symm⟩
  suffices key : Nonempty (row k N a s l ≅ 𝟙_ (purifiedSkein k N a s)) from ⟨e ≪≫ key.some⟩
  clear e
  induction l with
  | nil => exact ⟨Iso.refl _⟩
  | cons p l ih =>
    obtain ⟨μ, b⟩ := p
    obtain ⟨f⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hμ : μ ∈ levelDiagrams N K := hl _ List.mem_cons_self
    simp only [levelDiagrams, Set.mem_ofPred_eq] at hμ
    have h0 : μ.cells = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
      have hm : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2)
        ((YoungDiagram.mem_cells c).1 hc)
      have := YoungDiagram.mem_iff_lt_rowLen.1 hm
      have := YoungDiagram.mem_iff_lt_colLen.1 hm
      omega
    have h1 : μ.colLen 1 = 0 := by
      by_contra hne
      have hm : (0, 1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne)
      rw [← YoungDiagram.mem_cells, h0] at hm
      exact Finset.notMem_empty _ hm
    obtain ⟨y⟩ : Nonempty (youngImage k N a s μ ≅ 𝟙_ (purifiedSkein k N a s)) := by
      rw [youngImage_of_column k N a s h1, h0, Finset.card_empty]
      exact nonempty_antisymmetriserImage_zero_iso N a s
    cases b
    · exact ⟨(y ⊗ᵢ f) ≪≫ λ_ _⟩
    · exact ⟨((dualIso k N a s y ≪≫ rightDualIso
        (RightRigidCategory.rightDual (C := purifiedSkein k N a s) (𝟙_ _)).exact exactPairingUnit)
          ⊗ᵢ f) ≪≫ λ_ _⟩

/-- At `N = 1`, `K = 0` neither the point nor the zero idempotent of the unit object, a summand
of an object, is an object of the category: not all idempotents are adjoined. -/
theorem not_labelledObjects_one_zero (a s : kˣ) (has : a * s = 1) :
    ¬ labelledObjects k 1 a s 0 (point 1 a s) ∧
      ¬ labelledObjects k 1 a s 0 ((proj k 1 a s).obj (TensorCat.idempotentCompletion.mk
        (word k 1 a s []) 0 Limits.zero_comp)) := by
  have hu : 𝟙 (𝟙_ (purifiedSkein k 1 a s)) ≠ 0 := by
    refine id_unit_ne_zero 1 a s (id_skein_ne_zero 1 a s (by rwa [pow_one]) ?_ ?_)
    · obtain rfl := eq_inv_of_mul_eq_one_left has
      rw [inv_inv]
    · simp [QuantumGroup.qInt]
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · obtain ⟨e⟩ := (labelledObjects_iff_of_add_le_one 1 a s le_rfl _).1 hP
    refine hu (e.inv_hom_id.symm.trans ?_)
    rw [hom_unit_eq_zero 1 a s 1 one_ne_zero e.hom, Limits.comp_zero]
  · obtain ⟨e⟩ := (labelledObjects_iff_of_add_le_one 1 a s le_rfl _).1 hP
    refine hu (e.inv_hom_id.symm.trans ?_)
    have h0 : 𝟙 ((proj k 1 a s).obj (TensorCat.idempotentCompletion.mk
        (word k 1 a s []) 0 Limits.zero_comp : completedSkein k 1 a s)) = 0 := by
      rw [← CategoryTheory.Functor.map_id]
      exact (congrArg (proj k 1 a s).map (Idempotents.Karoubi.Hom.ext rfl)).trans
        ((negligibleSkeinIdeal k 1 a s).quotientFunctor.map_zero _ _)
    rw [← Category.comp_id e.inv, h0, Limits.comp_zero, Limits.zero_comp]

/-- `C_{2,1}` contains the row and the column of two cells and not the hook of three. -/
theorem levelDiagrams_two_one :
    let row : YoungDiagram := YoungDiagram.ofRowLens [2]
      (List.sortedGE_iff_pairwise.2 (by simp))
    let col : YoungDiagram := YoungDiagram.ofRowLens [1, 1]
      (List.sortedGE_iff_pairwise.2 (by simp))
    let hook : YoungDiagram := YoungDiagram.ofRowLens [2, 1]
      (List.sortedGE_iff_pairwise.2 (by simp))
    row ∈ levelDiagrams 2 1 ∧ col ∈ levelDiagrams 2 1 ∧ hook ∉ levelDiagrams 2 1 := by
  intro row col hook
  have key : ∀ (w : List ℕ) (hw : w.SortedGE) (r : ℕ), w[0]? = some r → (∀ x ∈ w, 0 < x) →
      ((YoungDiagram.ofRowLens w hw).rowLen 0 = r ∧
        (YoungDiagram.ofRowLens w hw).colLen 0 = w.length) := by
    intro w hw r hr hpos
    refine ⟨eq_of_forall_lt_iff fun j => ?_, eq_of_forall_lt_iff fun i => ?_⟩
    · rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_ofRowLens]
      obtain ⟨h0, rfl⟩ := List.getElem?_eq_some_iff.1 hr
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h0, h⟩⟩
    · rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_ofRowLens]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hpos _ (List.getElem_mem _)⟩⟩
  simp only [levelDiagrams, Set.mem_ofPred_eq, row, col, hook]
  rw [(key [2] _ 2 rfl (by simp)).1, (key [2] _ 2 rfl (by simp)).2,
    (key [1, 1] _ 1 rfl (by simp)).1, (key [1, 1] _ 1 rfl (by simp)).2,
    (key [2, 1] _ 2 rfl (by simp)).1, (key [2, 1] _ 2 rfl (by simp)).2]
  decide

/-- At the parameters of the sources every label has an idempotent: its object is cut out by the
Young idempotent. -/
theorem youngImage_source {N K : ℕ} (a : ℂˣ) {s : ℂˣ} (hs : IsPrimitiveRoot s (2 * (N + K)))
    {μ : YoungDiagram} (hμ : μ ∈ levelDiagrams N K) :
    ∃ hp : Homfly.youngMorphism a s (word ℂ N a s [false]) μ ≫
        Homfly.youngMorphism a s (word ℂ N a s [false]) μ =
          Homfly.youngMorphism a s (word ℂ N a s [false]) μ,
      youngImage ℂ N a s μ = (proj ℂ N a s).obj
        (TensorCat.idempotentCompletion.mk _ _ hp) := by
  simp only [levelDiagrams, Set.mem_ofPred_eq] at hμ
  have hp := Homfly.youngMorphism_comp_self a s _ (word ℂ N a s [false])
    (Homfly.SkeinCategory.map_crossing a _ _ _) rfl μ
    (Homfly.hookProduct_ne_zero s μ fun c hc h => by
      obtain ⟨i, j⟩ := c
      have hi := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells (i, j)).1 hc)
      have hj := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells (i, j)).1 hc)
      have h₃ := μ.rowLen_anti 0 i (Nat.zero_le i)
      have h₄ := μ.colLen_anti 0 j (Nat.zero_le j)
      have h0 : 0 < μ.hookLength (i, j) ∧ μ.hookLength (i, j) < N + K := by
        simp only [YoungDiagram.hookLength]
        omega
      rw [← pow_mul] at h
      have := Nat.le_of_dvd (by omega) (hs.dvd_of_pow_eq_one (2 * μ.hookLength (i, j))
        (Units.ext (by push_cast; exact h)))
      omega)
  exact ⟨hp, congrArg (proj ℂ N a s).obj (dif_pos hp)⟩

/-! ### The column -/

/-- For `N = 2` the column `1^N` has dimension `1`. -/
theorem ribbonDim_column_two (a s : kˣ) {K : ℕ} (hK : 1 ≤ K)
    (h2 : QuantumGroup.qInt s (2 : ℕ) ≠ 0) :
    TensorCat.ribbonDim (twist a s) (column (N := 2) a s hK) =
      𝟙 (𝟙_ (NegligibleSkeinCategory k 2 a s K)) :=
  (labelledObjects k 2 a s K).hom_ext
    ((TensorCat.ribbonDim_restrictTwist_hom (labelledObjects k 2 a s K) (purifiedTwist k 2 a s)
      (fun _ h => labelledObjects_dual k 2 a s h) (column (N := 2) a s hK)).trans
        (ribbonDim_antisymmetriserImage_two a s h2))

/-- For `N = 2` the framing coefficient of the column is `(a² s)²`. -/
theorem twist_column_two (a s : kˣ) {K : ℕ} (hK : 1 ≤ K)
    (h2 : QuantumGroup.qInt s (2 : ℕ) ≠ 0) :
    (twist a s).hom.app (column (N := 2) a s hK) =
      ((a : k) ^ 2 * (s : k)) ^ 2 • 𝟙 (column (N := 2) a s hK) :=
  (labelledObjects k 2 a s K).hom_ext (twist_antisymmetriserImage_two a s h2)

/-- At the parameters of the sources the column is cut out of the row of `N` points by `g_N`. -/
theorem column_source {N K : ℕ} (hK : 1 ≤ K) (a : ℂˣ) {s : ℂˣ}
    (hs : IsPrimitiveRoot s (2 * (N + K))) :
    ∃ hp : Homfly.antisymmetriser a s (word ℂ N a s [false]) N ≫
        Homfly.antisymmetriser a s (word ℂ N a s [false]) N =
          Homfly.antisymmetriser a s (word ℂ N a s [false]) N,
      (forget a s).obj (column a s hK) = (proj ℂ N a s).obj
        (TensorCat.idempotentCompletion.mk _ _ hp) :=
  ⟨antisymmetriser_comp_self_source hK a hs,
    congrArg (proj ℂ N a s).obj (dif_pos (antisymmetriser_comp_self_source hK a hs))⟩

/-- The corollary of the sources for every `N ≥ 2`: with `aᴺ s = 1` the column has dimension `1`,
trivial twist, crosses every object trivially and is invertible. -/
theorem column_transparent_source {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {a s : ℂˣ}
    (has : (a : ℂ) ^ N * (s : ℂ) = 1) (hs : IsPrimitiveRoot s (2 * (N + K))) :
    TensorCat.ribbonScalarDim ℂ (twist a s) (column (N := N) a s hK) = 1 ∧
      (twist a s).hom.app (column (N := N) a s hK) = 𝟙 _ ∧
      BraidedCategory.IsTransparent (column (N := N) a s hK) ∧
      TensorCat.IsInvertible (column (N := N) a s hK) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := SkeinStructure.NegligibleSkein.antisymmetriser_object
    (x := a) (s := s) hN hK has (by rw [← (hs.pow (by omega) rfl).eq_orderOf]; omega)
  exact ⟨h₂, h₃, h₄, h₁⟩

end SkeinStructure.NegligibleSkeinCategory.Test

end
