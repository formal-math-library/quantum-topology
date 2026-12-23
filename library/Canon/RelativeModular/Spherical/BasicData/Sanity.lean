/-
Tests of basic data.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.BasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.WeightRepWeight
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.TensorCat.HomSystemPivotal
import Canon.Lemmas.TensorCat.PointedFiber
import Canon.RelativeModular.Spherical.BasicData
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Tests of basic data

In any pivotal category basic data are determined by their objects, up to one scalar for each pair
`i, i*`, and they exist unless a self-dual object has a skew pairing with itself. Over the
endomorphisms of the unit they are the basic data of the source.

The lines `δ u` of an abelian group, with `δ u ⊗ δ v = δ (u + v)` and no morphism between different
ones, are pivotal by any character: for the trivial one they have basic data, for the sign of
`ℤ/2` they have none. The ordered group of the integers has no basic data either, because there are
morphisms between objects that are not isomorphic.
-/

namespace FurtherTheory.BasicDataSanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-! ### Properties -/

section Properties

variable {k : Type w} [CommRing k] [Nontrivial k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {I : Type*}
  {V : I → C}

/-- Property. Objects with different indices are not isomorphic. -/
theorem isEmpty_iso (D : BasicData k V) {i j : I} (h : i ≠ j) : IsEmpty (V i ≅ V j) :=
  ⟨fun e => h (BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero e)⟩

/-- Property. A simple object that is a direct sum of finitely many of the objects is isomorphic to
exactly one of them. -/
theorem existsUnique_iso (D : BasicData k V) {n : ℕ} (i : Fin n → I)
    (b : Limits.Bicone fun j => V (i j)) (hb : b.IsBilimit) (hs : ModifiedTrace.IsSimple k b.pt) :
    ∃! i, Nonempty (b.pt ≅ V i) := by
  obtain ⟨j, -⟩ : ∃ j : Fin n, True := by
    by_contra h
    have : IsEmpty (Fin n) := ⟨fun j => h ⟨j, trivial⟩⟩
    refine zero_ne_one (hs.1 (a₁ := (0 : k)) (a₂ := 1) ?_)
    have ht := Limits.IsBilimit.total hb
    rw [Finset.univ_eq_empty, Finset.sum_empty] at ht
    simp [← ht]
  obtain ⟨c, hc⟩ := hs.2 (b.π j ≫ b.ι j)
  have hc' : c • 𝟙 b.pt = b.π j ≫ b.ι j := hc
  have h1 : c = 1 := (D.isSimple (i j)).1 (by
    show c • 𝟙 (V (i j)) = (1 : k) • 𝟙 (V (i j))
    have := congrArg (fun f => b.ι j ≫ f ≫ b.π j) hc'
    simpa using this)
  have e : b.pt ≅ V (i j) :=
    ⟨b.π j, b.ι j, by rw [← hc', h1, one_smul], Limits.bicone_ι_π_self b j⟩
  exact ⟨i j, ⟨e⟩, fun l ⟨e'⟩ => BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero (e'.symm ≪≫ e)⟩

/-- Property. The index `i*` is the one `j` for which `V i` is dual to `V j`. -/
theorem star_eq_iff (D : BasicData k V) {i j : I} :
    D.star i = j ↔ Nonempty (V i ≅ ((V j)ᘁ : C)) :=
  D.star_eq_iff

omit [Nontrivial k] in
/-- Property. In a finite family the objects with `i* ≠ i` come in pairs, over every ring. -/
theorem even_card_star_ne [Finite I] (D : BasicData k V) :
    Even (Nat.card {i // D.star i ≠ i}) := by
  have := Fintype.ofFinite {i // D.star i ≠ i}
  let σ : Equiv.Perm {i // D.star i ≠ i} := Function.Involutive.toPerm
    (fun i => ⟨D.star i, fun h => i.2 (by rw [D.star_star] at h; exact h.symm)⟩)
    fun i => Subtype.ext (D.star_star i)
  by_contra h
  rw [Nat.card_eq_fintype_card, even_iff_two_dvd] at h
  obtain ⟨i, hi⟩ := σ.exists_fixed_point_of_prime (n := 1) h
    (Equiv.ext fun i => Subtype.ext (D.star_star i))
  exact i.2 (congrArg Subtype.val hi)

omit [Nontrivial k] in
/-- Property. The isomorphism `w_{i*}` is the pivotal isomorphism of `V i*` followed by the dual of
`w_i`. -/
theorem iso_eq_mate (D : BasicData k V) {i j : I} (h : D.star i = j) (h' : D.star j = i) :
    (D.iso j i h').hom =
      (PivotalCategoryB.pivotalIso (V j)).hom ≫ rightAdjointMate (D.iso i j h).hom :=
  (familyIso_iff _ _).1 (D.pairing_eq i j h h')

/-- Property. Simple objects, one of each class and closed under duals, have basic data exactly
when every self-dual one has an isomorphism with its dual that gives the same pairing from both
sides. -/
theorem nonempty_iff (hs : ∀ i, ModifiedTrace.IsSimple k (V i))
    (h0 : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) (hd : ∀ i, ∃ j, Nonempty (V i ≅ ((V j)ᘁ : C))) :
    Nonempty (BasicData k V) ↔ ∀ i, Nonempty (V i ≅ ((V i)ᘁ : C)) → ∃ u : V i ≅ ((V i)ᘁ : C),
      u.hom ▷ V i ≫ ε_ (V i) ((V i)ᘁ : C) = V i ◁ u.hom ≫
        (PivotalCategoryB.pivotalIso (V i)).hom ▷ ((V i)ᘁ : C) ≫
          ε_ ((V i)ᘁ : C) (((V i)ᘁ : C)ᘁ : C) :=
  nonempty_basicData_iff hs h0 hd

omit [Nontrivial k] in
/-- The source's case. Where the scalars are the endomorphisms of the unit, as in the source, basic
data are an involution and isomorphisms `w_i` with the law on the pairings, on objects `V i`
without morphisms between different ones whose endomorphisms are `a ⊗ id` for a unique
endomorphism `a` of the unit. -/
theorem nonempty_iff_unit [MonoidalPreadditive C] [MonoidalLinear k C]
    (hk : ModifiedTrace.IsSimple k (𝟙_ C)) :
    Nonempty (BasicData k V) ↔
      (∀ i, Function.Bijective fun a : 𝟙_ C ⟶ 𝟙_ C =>
        (λ_ (V i)).inv ≫ a ▷ V i ≫ (λ_ (V i)).hom) ∧
      (∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) ∧
      ∃ (s : I → I) (hs : ∀ i, s (s i) = i) (w : ∀ i, V i ≅ ((V (s i))ᘁ : C)), ∀ i,
        ((w (s i)).hom ≫ eqToHom (by rw [hs])) ▷ V i ≫ ε_ (V i) ((V i)ᘁ : C) =
          V (s i) ◁ (w i).hom ≫
            (PivotalCategoryB.pivotalIso (V (s i))).hom ▷ ((V (s i))ᘁ : C) ≫
              ε_ ((V (s i))ᘁ : C) (((V (s i))ᘁ : C)ᘁ : C) := by
  have hsimple : ∀ i, ModifiedTrace.IsSimple k (V i) ↔ Function.Bijective fun a : 𝟙_ C ⟶ 𝟙_ C =>
      (λ_ (V i)).inv ≫ a ▷ V i ≫ (λ_ (V i)).hom := fun i => by
    have h : (fun a : k => a • 𝟙 (V i)) = (fun a : 𝟙_ C ⟶ 𝟙_ C =>
        (λ_ (V i)).inv ≫ a ▷ V i ≫ (λ_ (V i)).hom) ∘ fun a : k => a • 𝟙 (𝟙_ C) := funext fun a => by
      simp
    rw [ModifiedTrace.IsSimple, h]
    exact Function.Bijective.of_comp_iff _ hk
  refine ⟨fun ⟨D⟩ => ⟨fun i => (hsimple i).1 (D.isSimple i), D.hom_eq_zero, D.star, D.star_star,
    fun i => D.iso i _ rfl, fun i => ?_⟩, fun ⟨h1, h0, s, hs, w, hw⟩ => ⟨{
      star := s
      star_star := hs
      isSimple := fun i => (hsimple i).2 (h1 i)
      hom_eq_zero := h0
      iso := fun i j h => w i ≪≫ eqToIso (by rw [h])
      pairing_eq := fun i j h h' => by
        subst h
        simpa using hw i }⟩⟩
  have key : ∀ j (h : D.star (D.star i) = j), (D.iso (D.star i) _ rfl).hom ≫ eqToHom (by rw [h]) =
      (D.iso (D.star i) j h).hom := fun j h => by
    subst h
    simp
  rw [key i (D.star_star i)]
  exact D.pairing_eq i _ rfl (D.star_star i)

/-- Property. Two basic data on the same objects have the same involution, and their isomorphisms
differ by a scalar for each index, the same for `i` and `i*`. -/
theorem exists_scalars [MonoidalPreadditive C] [MonoidalLinear k C] (D D' : BasicData k V) :
    D'.star = D.star ∧ ∃ c : I → kˣ, (∀ i, c (D.star i) = c i) ∧
      ∀ i j h h', (D'.iso i j h').hom = (c i : k) • (D.iso i j h).hom := by
  have hstar : D'.star = D.star := funext fun i => D'.star_eq_iff.2 ⟨D.iso i _ rfl⟩
  refine ⟨hstar, ?_⟩
  have key : ∀ i, ∃ c : kˣ, ∀ j h h', (D'.iso i j h').hom = (c : k) • (D.iso i j h).hom := by
    intro i
    obtain ⟨a, ha⟩ := (D.isSimple i).2
      ((D'.iso i _ (congrFun hstar i)).hom ≫ (D.iso i _ rfl).inv)
    obtain ⟨b, hb⟩ := (D.isSimple i).2
      ((D.iso i _ rfl).hom ≫ (D'.iso i _ (congrFun hstar i)).inv)
    simp only at ha hb
    have hab : a * b = 1 := (D.isSimple i).1 (by
      simp only [mul_smul, one_smul]
      rw [hb, ← Category.id_comp ((D.iso i _ rfl).hom ≫ _), ← Linear.smul_comp, ha]
      simp)
    refine ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, fun j h h' => ?_⟩
    subst h
    show _ = a • _
    rw [← Category.id_comp (D.iso i _ rfl).hom, ← Linear.smul_comp, ha]
    simp
  choose c hc using key
  refine ⟨c, fun i => Units.ext ((D.isSimple (D.star i)).1 ?_), fun i => hc i⟩
  have hi : D.star (D.star i) = i := D.star_star i
  have hi' : D'.star (D.star i) = i := (congrFun hstar _).trans hi
  have h1 := iso_eq_mate D' (congrFun hstar i) hi'
  rw [hc _ _ hi, hc i _ rfl, show rightAdjointMate ((c i : k) • (D.iso i _ rfl).hom) =
    (c i : k) • rightAdjointMate (D.iso i _ rfl).hom by simp [rightAdjointMate],
    Linear.comp_smul, ← iso_eq_mate D rfl hi] at h1
  have h2 := congrArg (· ≫ (D.iso _ _ hi).inv) h1
  simpa using h2

omit [Nontrivial k] in
/-- Property. Conversely the isomorphisms may be multiplied by invertible scalars, the same for `i`
and `i*`. -/
theorem exists_rescaled [MonoidalPreadditive C] [MonoidalLinear k C] (D : BasicData k V)
    (c : I → kˣ) (hc : ∀ i, c (D.star i) = c i) :
    ∃ D' : BasicData k V, ∃ h : D'.star = D.star, ∀ i j (hij : D.star i = j),
      (D'.iso i j (h ▸ hij)).hom = (c i : k) • (D.iso i j hij).hom := by
  refine ⟨{ D with
    iso := fun i j h =>
      { hom := (c i : k) • (D.iso i j h).hom
        inv := ((c i)⁻¹ : kˣ).val • (D.iso i j h).inv
        hom_inv_id := by simp [smul_smul]
        inv_hom_id := by simp [smul_smul] }
    pairing_eq := fun i j h h' => by
      subst h
      simp [hc, D.pairing_eq i _ rfl h'] }, rfl, fun i j hij => rfl⟩

end Properties

/-! ### Lines -/

section Lines

variable {Γ : Type} [AddCommGroup Γ]

/-- The lines of a group `Γ`: the objects are its elements, the product adds them, and the
morphisms from `u` to `v` are the rational numbers if `u = v` and zero otherwise. -/
abbrev Lines (Γ : Type) [AddCommGroup Γ] : Type := Pointed (trivialBicharacter Γ ℚ)

/-- The line of an element. -/
abbrev line (u : Γ) : Lines Γ := ⟨u⟩

/-- Different lines have no non-zero morphism. -/
theorem line_hom_eq_zero (u v : Γ) (h : u ≠ v) (f : line u ⟶ line v) : f = 0 :=
  Pointed.eq_zero_of_deg_ne f h

/-- A line is dual to the opposite line, and to no other. -/
theorem nonempty_iso_dual (u v : Γ) : Nonempty (line u ≅ ((line v)ᘁ : Lines Γ)) ↔ v = -u := by
  constructor
  · rintro ⟨e⟩
    have := Pointed.deg_eq_of_iso e
    rw [Pointed.deg_rightDual] at this
    exact (neg_eq_iff_eq_neg.2 this).symm
  · rintro rfl
    exact ⟨Pointed.isoOfUnit 1 (neg_neg u).symm⟩

/-- Example. All lines have basic data exactly when the pivotal isomorphism is the number one on
every line that is its own dual. -/
theorem nonempty_lines_iff [PivotalCategoryB (Lines Γ)] :
    Nonempty (BasicData ℚ (line : Γ → Lines Γ)) ↔
      ∀ u : Γ, u + u = 0 → Pointed.scalar (PivotalCategoryB.pivotalIso (line u)).hom = 1 := by
  rw [nonempty_iff (fun u => Pointed.isSimple _) line_hom_eq_zero
    fun u => ⟨-u, (nonempty_iso_dual u _).2 rfl⟩]
  simp only [familyIso_iff, nonempty_iso_dual, eq_neg_iff_add_eq_zero]
  refine forall_congr' fun u => forall_congr' fun hu => ⟨fun ⟨w, hw⟩ => ?_, fun h => ?_⟩
  · have hs := congrArg Pointed.scalar hw
    have h1 := congrArg Pointed.scalar w.hom_inv_id
    simp only [Pointed.scalar_comp, Pointed.scalar_id, Pointed.scalar_rightAdjointMate] at hs h1
    have hne : Pointed.scalar w.hom ≠ 0 := fun h => by simp [h] at h1
    exact mul_right_cancel₀ hne (hs.symm.trans (one_mul _).symm)
  · refine ⟨Pointed.isoOfUnit 1 (eq_neg_of_add_eq_zero_left hu), Pointed.hom_ext ?_⟩
    simp [h]

/-- Example. The lines of the integers have basic data for every pivotal structure. There is one
for every number `a`, by `a ^ n` on the line of `n`. -/
theorem exists_integers (a : ℚˣ) : ∃ _ : PivotalCategoryB (Lines ℤ),
    (∀ n : ℤ, Pointed.scalar (PivotalCategoryB.pivotalIso (line n)).hom = (a : ℚ) ^ n) ∧
      Nonempty (BasicData ℚ (line : ℤ → Lines ℤ)) := by
  let _ : PivotalCategoryB (Lines ℤ) := Pointed.pivotalOfCharacter (fun n : ℤ => a ^ n) (zpow_add a)
  have h (n : ℤ) : Pointed.scalar (PivotalCategoryB.pivotalIso (line n)).hom = (a : ℚ) ^ n := by
    simp
  refine ⟨inferInstance, h, nonempty_lines_iff.2 fun u hu => ?_⟩
  obtain rfl : u = 0 := by omega
  exact (h 0).trans (zpow_zero _)

/-- Non-example. The two lines of `ℤ/2` have a pivotal structure by signs, for which they have no
basic data: on the odd one, its own dual, the two pairings are opposite for every isomorphism. -/
theorem exists_signs : ∃ _ : PivotalCategoryB (Lines (ZMod 2)),
    Pointed.scalar (PivotalCategoryB.pivotalIso (line (1 : ZMod 2))).hom = -1 ∧
      IsEmpty (BasicData ℚ (line : ZMod 2 → Lines (ZMod 2))) := by
  let _ : PivotalCategoryB (Lines (ZMod 2)) :=
    Pointed.pivotalOfCharacter (fun z : ZMod 2 => if z = 0 then (1 : ℚˣ) else -1)
      (by decide +kernel)
  have h1 : Pointed.scalar (PivotalCategoryB.pivotalIso (line (1 : ZMod 2))).hom = -1 := by
    simp
  refine ⟨inferInstance, h1, not_nonempty_iff.1 fun h => ?_⟩
  have := h1.symm.trans (nonempty_lines_iff.1 h 1 (by decide))
  norm_num at this

/-- Value. On the lines the involution is the inverse of the group. -/
theorem star_lines [PivotalCategoryB (Lines Γ)] (D : BasicData ℚ (line : Γ → Lines Γ)) (u : Γ) :
    D.star u = -u :=
  D.star_eq_iff.2 ((nonempty_iso_dual u _).2 rfl)

/-- Value. The number of `w_{i*}` is that of `w_i` times that of the pivotal isomorphism. -/
theorem scalar_iso [PivotalCategoryB (Lines Γ)] (D : BasicData ℚ (line : Γ → Lines Γ)) {u v : Γ}
    (h : D.star u = v) (h' : D.star v = u) : Pointed.scalar (D.iso v u h').hom =
      Pointed.scalar (PivotalCategoryB.pivotalIso (line v)).hom *
        Pointed.scalar (D.iso u v h).hom := by
  have hs := congrArg Pointed.scalar (iso_eq_mate D h h')
  rwa [Pointed.scalar_comp, Pointed.scalar_rightAdjointMate] at hs

/-- Non-example. A line without its dual is not enough. -/
theorem isEmpty_one_line [PivotalCategoryB (Lines ℤ)] :
    IsEmpty (BasicData ℚ fun _ : Unit => line (1 : ℤ)) :=
  ⟨fun D => by simpa using (nonempty_iso_dual (1 : ℤ) 1).1 ⟨D.iso () _ rfl⟩⟩

/-- Non-example. No object may occur twice. -/
theorem isEmpty_twice [PivotalCategoryB (Lines ℤ)] :
    IsEmpty (BasicData ℚ fun _ : Bool => line (0 : ℤ)) :=
  ⟨fun D => (isEmpty_iso D Bool.false_ne_true).false (Iso.refl _)⟩

/-- Non-example. The objects must be simple: over the integers the line of zero is not, because its
endomorphisms are the rational numbers. -/
theorem isEmpty_not_simple [PivotalCategoryB (Lines ℤ)] :
    IsEmpty (BasicData ℤ fun _ : Unit => line (0 : ℤ)) :=
  ⟨fun D => by
    obtain ⟨n, hn⟩ := (D.isSimple ()).2 (Pointed.ofScalar (1 / 2) rfl)
    have hs : (n : ℚ) = 1 / 2 := by
      refine Eq.trans ?_ (congrArg Pointed.scalar hn)
      simp only [← Int.cast_smul_eq_zsmul ℚ n (𝟙 (line (0 : ℤ)))]
      simp
    have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by rw [hs]; norm_num : (2 * n : ℚ) = 1)
    omega⟩

end Lines

/-! ### The order of the integers -/

/-- Non-example. Different objects must have no morphism between them; it is not enough that they
are not isomorphic. In the linear category of the ordered group of the integers every object is
simple, no two are isomorphic and `-n` is the dual of `n`, but `0` has a morphism to `1`. -/
theorem isEmpty_order :
    (∀ n : ℤ, ModifiedTrace.IsSimple ℚ (⟨n⟩ : (HomSystem.ofLE ℚ ℚ ℤ).Cat)) ∧
    (∀ m n : ℤ, m ≠ n → IsEmpty ((⟨m⟩ : (HomSystem.ofLE ℚ ℚ ℤ).Cat) ≅ ⟨n⟩)) ∧
    IsEmpty (BasicData ℚ fun n : ℤ => (⟨n⟩ : (HomSystem.ofLE ℚ ℚ ℤ).Cat)) := by
  refine ⟨fun n => ⟨fun a b h => ?_, fun f => ⟨f.1, HomSystem.hom_ext ?_⟩⟩, fun m n h => ⟨fun e => ?_⟩,
    ⟨fun D => ?_⟩⟩
  · have h1 := congrArg Subtype.val h
    simpa using h1
  · simp
  · have hne {x y : ℤ} (e : (⟨x⟩ : (HomSystem.ofLE ℚ ℚ ℤ).Cat) ≅ ⟨y⟩) : x ≤ y := by
      by_contra hxy
      have h1 := congrArg Subtype.val e.hom_inv_id
      rw [HomSystem.eq_zero_of_not_le e.hom hxy] at h1
      simp at h1
    exact h (le_antisymm (hne e) (hne e.symm))
  · have h1 := congrArg Subtype.val (D.hom_eq_zero 0 1 zero_ne_one
      (HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le zero_le_one 1)))
    simp at h1

/-! ### Weight modules of quantum `sl(2)` -/

open QuantumGroup.SemiRestricted in
/-- Example. The weight modules `V_α` of quantum `sl(2)` at `q = exp (π i / r)`, one for each class
of numbers `α` modulo `2 r` that are not integers, have basic data with `α* = -α`. -/
theorem exists_weightModules (r : ℕ) [NeZero r] :
    ∃ D : BasicData ℂ fun a : {a : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) // ∀ n : ℤ, a ≠ (n : ℂ)} =>
        WeightRep.typical r (Quotient.out a.1),
      ∀ a, (D.star a).1 = -a.1 := by
  obtain ⟨d, hC, -⟩ := WeightRep.exists_isRelativeSpherical (r := r)
  have hr : 0 < r := NeZero.pos r
  let I := {a : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) // ∀ n : ℤ, a ≠ (n : ℂ)}
  let V : I → WeightRep r := fun a => WeightRep.typical r (Quotient.out a.1)
  have hout : ∀ a : I, ((Quotient.out a.1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ)) = a.1 :=
    fun a => Quotient.out_eq' a.1
  have hne : ∀ (a : I) (n : ℤ), (Quotient.out a.1 : ℂ) ≠ n := fun a n h => a.2 n (by
    rw [← h, hout])
  have hmod : ∀ x y : ℂ, (x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ)) = y ↔
      ∃ m : ℤ, y = x + 2 * r * m := fun x y => by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun m => ?_
    rw [zsmul_eq_mul]
    constructor <;> intro h <;> linear_combination -h
  have hs : ∀ a, ModifiedTrace.IsSimple ℂ (V a) := fun a => WeightRep.isSimple_typical hr (hne a)
  have hiso : ∀ a b, Nonempty (V a ≅ V b) → a = b := fun a b h => Subtype.ext (by
    rw [← hout a, ← hout b, hmod]
    exact (WeightRep.nonempty_typical_iso_iff hr (hne b)).1 h)
  have h0 : ∀ a b, a ≠ b → ∀ f : V a ⟶ V b, f = 0 := fun a b hab f => by
    by_cases hg : ((Quotient.out a.1 + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
        (Quotient.out b.1 + r - 1 : ℂ)
    · refine hC.generic_hom_eq_zero _ (WeightModules.notMem_range_of_ne_intCast (hne a)) _ _
        (WeightRep.hasDegree_typical _) (hg ▸ WeightRep.hasDegree_typical _) (hs a) (hs b)
        ⟨fun e => hab (hiso a b ⟨e⟩)⟩ f
    · exact hC.grading.eq_zero_of_ne (WeightRep.hasDegree_typical _)
        (WeightRep.hasDegree_typical _) hg f
  let neg : I → I := fun a => ⟨-a.1, fun n h => a.2 (-n) (by
    rw [← neg_neg a.1, h]; push_cast; rfl)⟩
  have hd : ∀ a, Nonempty (V a ≅ ((V (neg a))ᘁ : WeightRep r)) := fun a => by
    obtain ⟨e⟩ := WeightRep.nonempty_rightDual_iso (hne (neg a)) (Iso.refl (V (neg a)))
    obtain ⟨e'⟩ := (WeightRep.nonempty_typical_iso_iff hr (α := -(Quotient.out (neg a).1))
      (hne a)).2 ((hmod _ _).1 (by
        rw [QuotientAddGroup.mk_neg, hout, hout]
        exact neg_neg a.1))
    exact ⟨(e ≪≫ e').symm⟩
  obtain ⟨D⟩ := (nonempty_iff hs h0 fun a => ⟨neg a, hd a⟩).2 fun a ⟨e⟩ => by
    obtain ⟨w, -⟩ := existsUnique_familyIso (hd a).some
    have ha : -a.1 = a.1 := congrArg Subtype.val (hiso (neg a) a ⟨w ≪≫ e.symm⟩)
    obtain ⟨m, hm⟩ := (hmod (-(Quotient.out a.1)) (Quotient.out a.1)).1 (by
      rw [QuotientAddGroup.mk_neg, hout, ha])
    exact absurd (by push_cast; linear_combination hm / 2) (hne a (r * m))
  exact ⟨D, fun a => congrArg Subtype.val ((star_eq_iff D).2 (hd a))⟩

end FurtherTheory.BasicDataSanity
