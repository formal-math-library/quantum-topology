/-
Tests for categories of oriented families of surfaces and their chains.
-/
import Canon.StatementNotions.OpenModuli.OrientedMonoidal
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Tests for categories enriched in spaces with local systems

* The surfaces all of whose components are strips and discs without open boundaries: a disc has a
  brane on its boundary and a line in degree `1`, so two discs anticommute, and two equal ones have
  no chain with coefficients in an odd power.
* In every such category, surfaces with odd lines and no open boundaries anticommute.
-/

noncomputable section

namespace StatementNotions.OpenModuli.OrientedCategorySanity

universe u

open CategoryTheory Simplicial OrientedSimplicialSet ChainFactorization

section Identifications

open ChainFactorization.BoundaryIso

variable {L : Type u} {α α' α'' β β' β'' γ γ' : OpenClosedBoundary L}

/-- Unions of identifications are composed part by part. -/
theorem union_trans_union (e : BoundaryIso α α') (f : BoundaryIso β β') (e' : BoundaryIso α' α'')
    (f' : BoundaryIso β' β'') :
    (e.union f).trans (e'.union f') = (e.trans e').union (f.trans f') := by
  refine ext_apply (fun c => ?_) fun o => ?_
  · show ((e'.union f').closed ((e.union f).closed c)).val = _
    induction c using Fin.addCases with
    | left i => rw [union_closed_castAdd, union_closed_castAdd, union_closed_castAdd]; rfl
    | right i => rw [union_closed_natAdd, union_closed_natAdd, union_closed_natAdd]; rfl
  · show ((e'.union f').intervals ((e.union f).intervals o)).val = _
    induction o using Fin.addCases with
    | left i => rw [union_intervals_castAdd, union_intervals_castAdd, union_intervals_castAdd]; rfl
    | right i => rw [union_intervals_natAdd, union_intervals_natAdd, union_intervals_natAdd]; rfl

/-- Rebracketing is natural. -/
theorem union_trans_assoc (e : BoundaryIso α α') (f : BoundaryIso β β') (g : BoundaryIso γ γ') :
    ((e.union f).union g).trans (assoc α' β' γ') =
      (assoc α β γ).trans (e.union (f.union g)) := by
  refine ext_apply (fun x => ?_) fun x => ?_
  · show (((e.union f).union g).closed x).val = ((e.union (f.union g)).closed _).val
    induction x using Fin.addCases with
    | left x =>
      induction x using Fin.addCases with
      | left i =>
        refine (congrArg Fin.val ((union_closed_castAdd _ g _).trans
          (congrArg _ (union_closed_castAdd e f i)))).trans ?_
        exact (congrArg Fin.val (union_closed_castAdd e (f.union g) i)).symm
      | right i =>
        refine (congrArg Fin.val ((union_closed_castAdd _ g _).trans
          (congrArg _ (union_closed_natAdd e f i)))).trans ?_
        exact (congrArg Fin.val ((union_closed_natAdd e (f.union g) (Fin.castAdd _ i)).trans
          (congrArg _ (union_closed_castAdd f g i)))).symm
    | right i =>
      refine (congrArg Fin.val (union_closed_natAdd _ g i)).trans ?_
      refine Eq.trans ?_ (congrArg (fun x => ((e.union (f.union g)).closed x).val)
        (show Fin.natAdd α.numClosed (Fin.natAdd β.numClosed i) =
          (assoc α β γ).closed (Fin.natAdd _ i) from
            Fin.ext (Nat.add_assoc α.numClosed β.numClosed i.val).symm))
      exact (Nat.add_assoc _ _ _).trans (congrArg Fin.val ((union_closed_natAdd e (f.union g)
        (Fin.natAdd _ i)).trans (congrArg _ (union_closed_natAdd f g i)))).symm
  · show (((e.union f).union g).intervals x).val = ((e.union (f.union g)).intervals _).val
    induction x using Fin.addCases with
    | left x =>
      induction x using Fin.addCases with
      | left i =>
        refine (congrArg Fin.val ((union_intervals_castAdd _ g _).trans
          (congrArg _ (union_intervals_castAdd e f i)))).trans ?_
        exact (congrArg Fin.val (union_intervals_castAdd e (f.union g) i)).symm
      | right i =>
        refine (congrArg Fin.val ((union_intervals_castAdd _ g _).trans
          (congrArg _ (union_intervals_natAdd e f i)))).trans ?_
        exact (congrArg Fin.val ((union_intervals_natAdd e (f.union g) (Fin.castAdd _ i)).trans
          (congrArg _ (union_intervals_castAdd f g i)))).symm
    | right i =>
      refine (congrArg Fin.val (union_intervals_natAdd _ g i)).trans ?_
      refine Eq.trans ?_ (congrArg (fun x => ((e.union (f.union g)).intervals x).val)
        (show Fin.natAdd α.numOpen (Fin.natAdd β.numOpen i) =
          (assoc α β γ).intervals (Fin.natAdd _ i) from
            Fin.ext (Nat.add_assoc α.numOpen β.numOpen i.val).symm))
      exact (Nat.add_assoc _ _ _).trans (congrArg Fin.val ((union_intervals_natAdd e (f.union g)
        (Fin.natAdd _ i)).trans (congrArg _ (union_intervals_natAdd f g i)))).symm

/-- The exchange is natural. -/
theorem union_trans_swap (e : BoundaryIso α α') (f : BoundaryIso β β') :
    (e.union f).trans (swap α' β') = (swap α β).trans (f.union e) := by
  refine ext_apply (fun c => ?_) fun o => ?_
  · show ((swap α' β').closed ((e.union f).closed c)).val = ((f.union e).closed _).val
    induction c using Fin.addCases with
    | left i =>
      rw [union_closed_castAdd, show (swap α β).closed (Fin.castAdd _ i) = Fin.natAdd _ i from
        finAddFlip_apply_castAdd i β.numClosed, union_closed_natAdd]
      exact congrArg Fin.val (finAddFlip_apply_castAdd _ β'.numClosed)
    | right i =>
      rw [union_closed_natAdd, show (swap α β).closed (Fin.natAdd _ i) = Fin.castAdd _ i from
        finAddFlip_apply_natAdd i α.numClosed, union_closed_castAdd]
      exact congrArg Fin.val (finAddFlip_apply_natAdd _ α'.numClosed)
  · show ((swap α' β').intervals ((e.union f).intervals o)).val = ((f.union e).intervals _).val
    induction o using Fin.addCases with
    | left i =>
      rw [union_intervals_castAdd, show (swap α β).intervals (Fin.castAdd _ i) = Fin.natAdd _ i from
        finAddFlip_apply_castAdd i β.numOpen, union_intervals_natAdd]
      exact congrArg Fin.val (finAddFlip_apply_castAdd _ β'.numOpen)
    | right i =>
      rw [union_intervals_natAdd, show (swap α β).intervals (Fin.natAdd _ i) = Fin.castAdd _ i from
        finAddFlip_apply_natAdd i α.numOpen, union_intervals_castAdd]
      exact congrArg Fin.val (finAddFlip_apply_natAdd _ α'.numOpen)

/-- A union with no boundaries on the left is natural. -/
theorem union_trans_emptyUnion {α β : OpenBoundary L} (e : BoundaryIso α.1 β.1) :
    ((refl (OpenBoundary.empty L).1).union e).trans β.emptyUnion = α.emptyUnion.trans e := by
  refine ext_apply (fun c => ?_) fun o => ?_
  · show (((refl (OpenBoundary.empty L).1).union e).closed c).val = (e.closed _).val
    induction c using Fin.addCases with
    | left i => exact i.elim0
    | right i =>
      rw [union_closed_natAdd, show α.emptyUnion.closed (Fin.natAdd _ i) = i from
        Fin.ext (Nat.zero_add _)]
      exact Nat.zero_add _
  · show (((refl (OpenBoundary.empty L).1).union e).intervals o).val = (e.intervals _).val
    induction o using Fin.addCases with
    | left i => exact i.elim0
    | right i =>
      rw [union_intervals_natAdd, show α.emptyUnion.intervals (Fin.natAdd _ i) = i from
        Fin.ext (Nat.zero_add _)]
      exact Nat.zero_add _

end Identifications

section Discs

variable {L : Type u}

/-- Two discs anticommute. -/
def Exchange (L : Type u) (x y : FreeMonoid L × ℤˣ) : Prop :=
  ∃ a b : L, x = (.of a * .of b, 1) ∧ y = (.of b * .of a, -1)

/-- The sets of discs, each with one brane, with an orientation of the sum of their lines: words in
the branes with a sign. -/
abbrev Discs (L : Type u) : Type u := (conGen (Exchange L)).Quotient

/-- A disc with the brane `a`. -/
def disc (a : L) : Discs L := ((FreeMonoid.of a, 1) : FreeMonoid L × ℤˣ)

/-- A sign, with no disc. -/
def sign (L : Type u) : ℤˣ →* Discs L :=
  (conGen (Exchange L)).mk'.comp (MonoidHom.inr (FreeMonoid L) ℤˣ)

/-- The number of discs. -/
def count : Discs L →* Multiplicative ℤ :=
  (conGen (Exchange L)).lift
    ((FreeMonoid.lift fun _ => Multiplicative.ofAdd (1 : ℤ)).comp (MonoidHom.fst (FreeMonoid L) ℤˣ))
    (Con.conGen_le.2 fun _ _ h => by
      obtain ⟨a, b, rfl, rfl⟩ := h
      simp [Con.ker_rel])

theorem sign_mul_comm (s : ℤˣ) (x : Discs L) : sign L s * x = x * sign L s := by
  induction x using Con.induction_on with | _ x => ?_
  exact congrArg (conGen (Exchange L)).mk'
    (show (1, s) * x = x * (1, s) from Prod.ext (by simp) (mul_comm s x.2))

theorem disc_mul_disc (a b : L) : disc a * disc b = sign L (-1) * (disc b * disc a) :=
  ((conGen (Exchange L)).eq.2 (ConGen.Rel.of _ _ ⟨a, b, rfl, rfl⟩)).trans
    (congrArg _ (Prod.ext (one_mul _).symm (by simp)))

theorem count_sign (s : ℤˣ) : count (sign L s) = 1 := rfl

theorem count_disc (a : L) : count (disc a) = Multiplicative.ofAdd 1 := rfl

/-- Every set of discs is a product of discs, up to sign. -/
theorem discs_induction {p : Discs L → Prop} (h1 : ∀ s, p (sign L s))
    (h : ∀ a x, p x → p (disc a * x)) (x : Discs L) : p x := by
  induction x using Con.induction_on with | _ x => ?_
  obtain ⟨w, s⟩ := x
  induction w using FreeMonoid.inductionOn' with
  | one => exact h1 s
  | of_mul a w ih =>
    have h' := h a _ ih
    rwa [disc, ← Con.coe_mul, Prod.mk_mul_mk, one_mul] at h'

theorem sign_mul_left (s : ℤˣ) (x y : Discs L) : x * (sign L s * y) = sign L s * (x * y) := by
  rw [← mul_assoc, ← sign_mul_comm, mul_assoc]

theorem disc_mul_comm (a : L) (y : Discs L) :
    disc a * y = sign L (count y).toAdd.negOnePow * (y * disc a) := by
  induction y using discs_induction with
  | h1 s =>
    rw [count_sign, toAdd_one, Int.negOnePow_zero, map_one, one_mul, sign_mul_comm]
  | h b y ih =>
    rw [← mul_assoc, disc_mul_disc, mul_assoc, mul_assoc, ih, sign_mul_left, map_mul, toAdd_mul,
      count_disc, toAdd_ofAdd, Int.negOnePow_add, Int.negOnePow_one, map_mul, mul_assoc, mul_assoc]

/-- The lines of `m` and of `n` discs pass each other with the sign `(-1)^(m n)`. -/
theorem mul_comm_sign (x y : Discs L) :
    x * y = sign L ((count x).toAdd * (count y).toAdd).negOnePow * (y * x) := by
  induction x using discs_induction with
  | h1 s =>
    rw [count_sign, toAdd_one, zero_mul, Int.negOnePow_zero, map_one, one_mul, sign_mul_comm]
  | h b x ih =>
    rw [mul_assoc, ih, sign_mul_left, ← mul_assoc (disc b), disc_mul_comm, map_mul, toAdd_mul,
      count_disc, toAdd_ofAdd, add_mul, one_mul, add_comm, Int.negOnePow_add, map_mul, mul_assoc,
      mul_assoc, mul_assoc]

/-- The surfaces made of strips and discs: constant families. -/
def surfaces (α β : OpenBoundary L) : OrientedSimplicialSet.{u} where
  simplices :=
    { obj := fun _ => BoundaryIso α.1 β.1 × Discs L
      map := fun _ => 𝟙 _ }
  reverse σ := (σ.1, sign L (-1) * σ.2)
  degree σ := (count σ.2).toAdd
  reverse_reverse σ := Prod.ext rfl (by simp [← mul_assoc, ← map_mul])
  map_reverse _ _ := rfl
  degree_reverse σ := by simp [count_sign]
  degree_map _ _ := rfl

theorem turn_surfaces {α β : OpenBoundary L} (k : ℤ) {n : ℕ}
    (σ : (surfaces α β).simplices _⦋n⦌) : (surfaces α β).turn k σ =
      (σ.1, sign L k.negOnePow * σ.2) := by
  rw [turn]
  split_ifs with h
  · rw [Int.negOnePow_even _ h, map_one, one_mul]
    rfl
  · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.1 h)]
    rfl

/-- Strips and discs form a symmetric monoidal category with lines. -/
def discCategory (L : Type u) : OrientedCategory L where
  hom := surfaces
  strip _ e := (e, 1)
  comp α β γ :=
    { toFun := fun _ f e => (e.1.trans f.1, f.2 * e.2)
      map_toFun := fun _ _ _ => rfl
      reverse_left := fun _ f e => Prod.ext rfl (mul_assoc _ _ _)
      reverse_right := fun _ f e => Prod.ext rfl (sign_mul_left _ _ _)
      degree_toFun := fun _ f e => by simp [surfaces] }
  union α α' β β' :=
    { toFun := fun _ e f => (e.1.union f.1, e.2 * f.2)
      map_toFun := fun _ _ _ => rfl
      reverse_left := fun _ f e => Prod.ext rfl (mul_assoc _ _ _)
      reverse_right := fun _ f e => Prod.ext rfl (sign_mul_left _ _ _)
      degree_toFun := fun _ f e => by simp [surfaces] }
  map_strip _ _ := rfl
  degree_strip _ _ := rfl
  comp_assoc _ z y x := Prod.ext (BoundaryIso.trans_assoc _ _ _).symm (mul_assoc _ _ _)
  strip_comp _ x := Prod.ext (BoundaryIso.trans_refl _) (one_mul _)
  comp_strip _ x := Prod.ext (BoundaryIso.refl_trans _) (mul_one _)
  strip_trans _ _ _ := Prod.ext rfl (one_mul _)
  union_strip _ _ _ := Prod.ext rfl (one_mul _)
  interchange n x' y' x y := by
    rw [turn_surfaces]
    refine Prod.ext (union_trans_union _ _ _ _) ?_
    show x'.2 * y'.2 * (x.2 * y.2) = sign L _ * (x'.2 * x.2 * (y'.2 * y.2))
    rw [mul_assoc, ← mul_assoc y'.2, mul_comm_sign y'.2, mul_assoc, sign_mul_left, mul_assoc,
      mul_assoc]
    rfl
  union_assoc _ x y z := Prod.ext (union_trans_assoc _ _ _) (by
    show 1 * (x.2 * y.2 * z.2) = x.2 * (y.2 * z.2) * 1
    rw [one_mul, mul_one, mul_assoc])
  union_swap _ x y := by
    rw [turn_surfaces]
    refine Prod.ext (union_trans_swap _ _) ?_
    show 1 * (x.2 * y.2) = sign L _ * (y.2 * x.2 * 1)
    rw [one_mul, mul_one, mul_comm_sign]
    rfl
  union_empty _ x := Prod.ext (union_trans_emptyUnion _) (by
    show 1 * (1 * x.2) = x.2 * 1
    rw [one_mul, one_mul, mul_one])

variable {K : Type u} [CommRing K] {d : ℤ}

/-- The chain of a set of discs. -/
def discChain (K : Type u) [CommRing K] (d : ℤ) (x : Discs L) :
    (surfaces (OpenBoundary.empty L) (OpenBoundary.empty L)).Chains K d :=
  chain K d (n := 0) (BoundaryIso.refl _, x)

/-- With odd powers of the lines, two discs with the same brane are no chain. -/
theorem discChain_mul_self [Invertible (2 : K)] (hd : Odd d) (a : L) :
    discChain K d (disc a * disc a) = 0 := by
  have h := chain_reverse (K := K) (d := d) (n := 0)
    (X := surfaces (OpenBoundary.empty L) (OpenBoundary.empty L))
    (BoundaryIso.refl _, disc a * disc a)
  rw [Int.negOnePow_odd d hd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_smul, show (surfaces (OpenBoundary.empty L) (OpenBoundary.empty L)).reverse (n := 0)
      (BoundaryIso.refl _, disc a * disc a) = (BoundaryIso.refl _, disc a * disc a) from
        Prod.ext rfl (disc_mul_disc a a).symm] at h
  have h2 : (2 : K) • discChain K d (disc a * disc a) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  simpa using congrArg (fun x => (⅟2 : K) • x) h2

/-- With even powers of the lines, all sets of discs are chains. -/
theorem discChain_ne_zero [Nontrivial K] (hd : Even d) (x : Discs L) : discChain K d x ≠ 0 := by
  let φ : (surfaces (OpenBoundary.empty L) (OpenBoundary.empty L)).Chains K d →ₗ[K] K :=
    lift (fun n _ => if n = 0 then 1 else 0) (fun n σ => by simp [Int.negOnePow_even d hd])
      fun n σ h => if_neg fun h0 => by
        subst h0
        simp at h
  intro h
  have h1 : φ (discChain K d x) = 1 := lift_chain _ _ _ _
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- `n` discs have degree `n d`. -/
theorem discChain_mem (x : Discs L) :
    discChain K d x ∈ (surfaces _ _).ofDegree K d (d * (count x).toAdd) := by
  have h := chain_mem (K := K) (d := d) (n := 0)
    (X := surfaces (OpenBoundary.empty L) (OpenBoundary.empty L)) (BoundaryIso.refl _, x)
  rwa [Nat.cast_zero, zero_add] at h

end Discs

section General

variable {L : Type u} (S : OrientedCategory L) {K : Type u} [CommRing K] {d : ℤ}

/-- Surfaces without open boundaries and with odd lines anticommute. -/
theorem union_eq_reverse {n : ℕ}
    {x y : (S.hom (OpenBoundary.empty L) (OpenBoundary.empty L)).simplices _⦋n⦌}
    (hx : Odd ((S.hom _ _).degree x)) (hy : Odd ((S.hom _ _).degree y)) :
    (S.union _ _ _ _).toFun n x y = (S.hom _ _).reverse ((S.union _ _ _ _).toFun n y x) := by
  have h := S.union_swap n x y
  have e : BoundaryIso.swap (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 =
      BoundaryIso.refl ((OpenBoundary.empty L).union (OpenBoundary.empty L)).1 :=
    BoundaryIso.ext_apply (fun c => c.elim0) fun o => o.elim0
  rw [e, S.strip_comp, S.comp_strip, turn, if_neg (Int.not_even_iff_odd.2 (hx.mul hy))] at h
  exact h

/-- Two copies of a surface without open boundaries and with an odd line have a symmetry that
changes the orientation, so genuine lines cannot be united in this way. -/
theorem exists_reverse_eq {n : ℕ}
    (x : (S.hom (OpenBoundary.empty L) (OpenBoundary.empty L)).simplices _⦋n⦌)
    (hx : Odd ((S.hom _ _).degree x)) :
    ∃ z, (S.hom ((OpenBoundary.empty L).union (OpenBoundary.empty L))
      ((OpenBoundary.empty L).union (OpenBoundary.empty L))).reverse (n := n) z = z :=
  ⟨_, (union_eq_reverse S hx hx).symm⟩

variable {α β γ : OpenBoundary L}

/-- A family of surfaces with an orientation, as a morphism of the category of chains. -/
def family (K : Type u) [CommRing K] (d : ℤ) {n : ℕ} (f : (S.hom α β).simplices _⦋n⦌) :
    (⟨α⟩ : S.ChainCategory K d) ⟶ ⟨β⟩ := chain K d f

/-- A morphism of degree `n + d e` for a family of dimension `n` with lines of degree `e`. -/
theorem family_mem {n : ℕ} (f : (S.hom α β).simplices _⦋n⦌) :
    family S K d f ∈ ChainDGCategory.homDeg (R := K) (⟨α⟩ : S.ChainCategory K d) ⟨β⟩
      (n + d * (S.hom α β).degree f) := chain_mem f

/-- Strips are isomorphisms. -/
theorem family_strip_comp (e : BoundaryIso α.1 β.1) (f : BoundaryIso β.1 γ.1) :
    family S K d (S.strip 0 e) ≫ family S K d (S.strip 0 f) =
      family S K d (S.strip 0 (e.trans f)) := S.comp_stripChain_stripChain e f

/-- Gluing single strips to a family. -/
theorem family_comp_strip {n : ℕ} (x : (S.hom α β).simplices _⦋n⦌) (e : BoundaryIso β.1 γ.1) :
    family S K d x ≫ family S K d (S.strip 0 e) =
      family S K d ((S.comp α β γ).toFun n (S.strip n e) x) := S.comp_stripChain_left e x

end General

end StatementNotions.OpenModuli.OrientedCategorySanity

end
