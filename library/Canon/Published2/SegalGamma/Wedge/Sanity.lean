import Canon.HigherCat.Gamma.Sanity
import Canon.HigherCat.SpecialGamma
import Canon.Lemmas.HigherCat.GammaSmashSegal
import Canon.Lemmas.Links2.SegalGamma.Wedge
import Canon.Published2.SegalGamma.Wedge
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Tests for the wedge of finite pointed sets

The wedge of `⟨a⟩` and `⟨b⟩` is `⟨a + b⟩`, that of no object is `⟨0⟩` and that of one object is the
object.  An element of the wedge other than the base point lies in exactly one member, so the
wedge is the disjoint union with the base points identified.  The inclusions are a coproduct
cofan of `Γ`, and `Γ` has no other coproduct of the family: the smash product `⟨6⟩` of `⟨2⟩` and
`⟨3⟩` is none.
-/

namespace Published2.SegalGamma.WedgeTests

open CategoryTheory HigherCat Limits

variable {k : ℕ}

/-- The wedge of `⟨a⟩` and `⟨b⟩` is `⟨a + b⟩`. -/
theorem wedge_obj_pair (a b : ℕ) : (wedge 2).obj ![a, b] = (a + b : ℕ) :=
  Fin.sum_univ_two (M := ℕ) ![a, b]

/-- The wedge of no object is `⟨0⟩`, the zero object of `Γ`. -/
theorem wedge_obj_empty (m : Fin 0 → SegalGamma) : (wedge 0).obj m = (0 : ℕ) :=
  rfl

/-- The wedge of one object is the object. -/
theorem wedge_obj_single (a : ℕ) : (wedge 1).obj ![a] = a :=
  Fin.sum_univ_one (M := ℕ) ![a]

/-- The wedge of two pointed maps from `⟨2⟩` to itself, of which the first has the values `2, 0` and
the second the values `1, 1`, has the values `2, 0, 3, 3`: the elements of the first member have the
numbers `1, 2`, those of the second the numbers `3, 4`. -/
theorem wedge_map_val (x : Fin 5) :
    Fin.val (n := 5) (((wedge 2).map (X := fun _ => (2 : ℕ))
      (Y := fun _ => (2 : ℕ)) fun i =>
        SegalGamma.ofFun (![![2, 0], ![1, 1]] i)).hom.toFun x) = ![0, 2, 0, 3, 3] x := by
  revert x
  decide

/-- The inclusion of the member number `i` sends its element number `y + 1` to the element of the
wedge with the number `m_0 + ⋯ + m_{i-1} + y + 1`. -/
theorem wedgeIncl_succ_val (m : Fin k → ℕ) (i : Fin k) (y : Fin (m i)) :
    Fin.val (n := (∑ i, m i) + 1) ((wedgeIncl (k := k) m i).hom.toFun (Fin.succ y)) =
      (∑ j : Fin i, m (Fin.castLE i.2.le j)) + y + 1 :=
  congrArg (· + 1) (finSigmaFinEquiv_apply (n := m) ⟨i, y⟩)

/-- Every element of the wedge other than the base point comes from exactly one element of exactly
one member, and that element is not the base point: the wedge is the disjoint union of the members
with their base points identified. -/
theorem existsUnique_wedgeIncl (m : Fin k → ℕ) (x : Fin ((∑ i, m i) + 1)) (hx : x ≠ 0) :
    ∃! p : Σ i, Fin (m i + 1), (wedgeIncl (k := k) m p.1).hom.toFun p.2 = x := by
  obtain ⟨z, rfl⟩ := Fin.exists_succ_eq.2 hx
  obtain ⟨⟨i, y⟩, rfl⟩ := (finSigmaFinEquiv (n := m)).surjective z
  refine ⟨⟨i, y.succ⟩, rfl, ?_⟩
  rintro ⟨i', y'⟩ h
  rcases Fin.eq_zero_or_eq_succ y' with rfl | ⟨y', rfl⟩
  · exact absurd h.symm (Fin.succ_ne_zero _)
  · have h' := (finSigmaFinEquiv (n := m)).injective (Fin.succ_injective _ h)
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h'
    obtain rfl := eq_of_heq h'
    rfl

/-- The identity of the wedge corresponds to the family of the inclusions, and composing a map out
of the wedge with a pointed map `g` composes the members of its family with `g`. -/
theorem wedgeHomEquiv_id_comp (m : Fin k → SegalGamma) {n n' : SegalGamma} (f : (wedge k).obj m ⟶ n)
    (g : n ⟶ n') (i : Fin k) :
    wedgeHomEquiv m ((wedge k).obj m) (𝟙 _) i = wedgeIncl m i ∧
      wedgeHomEquiv m n' (f ≫ g) i = wedgeHomEquiv m n f i ≫ g :=
  ⟨Category.comp_id (wedgeIncl m i), (Category.assoc (wedgeIncl m i) f g).symm⟩

/-- There are `(n + 1) ^ (m_1 + ⋯ + m_k)` families of pointed maps from `⟨m_1⟩, …, ⟨m_k⟩` to `⟨n⟩`,
as many as pointed maps from the wedge to `⟨n⟩`. -/
theorem card_family (m : Fin k → ℕ) (n : ℕ) :
    Nat.card (∀ i, SegalGamma.ofNat (m i) ⟶ SegalGamma.ofNat n) = (n + 1) ^ ∑ i, m i :=
  (Nat.card_congr (wedgeHomEquiv (k := k) m n).symm).trans (SegalGamma.card_hom (∑ i, m i) n)

/-- The wedge with its inclusions is the coproduct of the family in `Γ`. -/
theorem nonempty_isColimit_wedgeIncl (m : Fin k → SegalGamma) :
    Nonempty (IsColimit (Cofan.mk ((wedge k).obj m) (wedgeIncl m))) :=
  ⟨Cofan.IsColimit.mk _ (fun c => (wedgeHomEquiv m c.pt).symm c.inj)
    (fun c i => wedgeIncl_comp_wedgeHomEquiv_symm m c.pt c.inj i)
    fun c _ h => (wedgeHomEquiv m c.pt).injective <|
      (funext h).trans ((wedgeHomEquiv m c.pt).apply_symm_apply c.inj).symm⟩

/-- An object of `Γ` is a coproduct of a finite family only if it is the wedge of the family. -/
theorem pt_eq_wedge_of_isColimit (m : Fin k → SegalGamma) (c : Cofan m) (hc : IsColimit c) :
    c.pt = (wedge k).obj m := by
  obtain ⟨h⟩ := nonempty_isColimit_wedgeIncl m
  exact (SegalGamma.nonempty_iso_iff _ _).1 ⟨hc.coconePointUniqueUpToIso h⟩

/-- The smash product `⟨6⟩` of `⟨2⟩` and `⟨3⟩` is not their coproduct. -/
theorem not_isColimit_smash (c : Cofan ![SegalGamma.ofNat 2, SegalGamma.ofNat 3])
    (h : c.pt = SegalGamma.ofNat 6) : IsEmpty (IsColimit c) :=
  ⟨fun hc => absurd (h.symm.trans ((pt_eq_wedge_of_isColimit _ c hc).trans
    (wedge_obj_pair 2 3))) (by decide : (6 : ℕ) ≠ 2 + 3)⟩

/-- The wedge of a family of pointed maps `f_i` sends an element `y` of the member number `i` to
the element `f_i y` of the member number `i`. -/
theorem wedge_map_wedgeIncl {m n : Fin k → SegalGamma} (f : m ⟶ n) (i : Fin k) :
    wedgeIncl m i ≫ (wedge k).map f = f i ≫ wedgeIncl n i :=
  wedgeIncl_comp_map f i

/-- The two maps that collapse `⟨a + b⟩` onto its first `a` and onto its last `b` elements are the
projections of the wedge of `⟨a⟩` and `⟨b⟩`: the first is the identity on `⟨a⟩` and sends `⟨b⟩` to
the base point, the second sends `⟨a⟩` to the base point and is the identity on `⟨b⟩`. -/
theorem wedgeIncl_comp_collapse (a b : ℕ) :
    (∀ y : Fin (a + 1), (SegalGamma.collapseLeft a b).hom.toFun
      ((wedgeIncl ![a, b] 0 ≫ eqToHom (wedge_obj_pair a b)).hom.toFun y) = y) ∧
    (∀ y : Fin (b + 1), (SegalGamma.collapseLeft a b).hom.toFun
      ((wedgeIncl ![a, b] 1 ≫ eqToHom (wedge_obj_pair a b)).hom.toFun y) = (0 : Fin (a + 1))) ∧
    (∀ y : Fin (a + 1), (SegalGamma.collapseRight a b).hom.toFun
      ((wedgeIncl ![a, b] 0 ≫ eqToHom (wedge_obj_pair a b)).hom.toFun y) = (0 : Fin (b + 1))) ∧
    ∀ y : Fin (b + 1), (SegalGamma.collapseRight a b).hom.toFun
      ((wedgeIncl ![a, b] 1 ≫ eqToHom (wedge_obj_pair a b)).hom.toFun y) = y := by
  have h (i : Fin 2) (y : Fin (![a, b] i)) :
      ((wedgeIncl ![a, b] i ≫ eqToHom (wedge_obj_pair a b)).hom.toFun y.succ : Fin (a + b + 1)).val =
        (∑ j : Fin i, ![a, b] (Fin.castLE i.2.le j)) + y + 1 :=
    (SegalGamma.eqToHom_hom_toFun_val (a := ∑ i, ![a, b] i) (wedge_obj_pair a b) _).trans
      (wedgeIncl_succ_val ![a, b] i y)
  have h₀ (y : Fin a) : ((wedgeIncl ![a, b] 0 ≫ eqToHom (wedge_obj_pair a b)).hom.toFun
      (Fin.succ y) : Fin (a + b + 1)).val = y + 1 := (h 0 y).trans (by simp)
  have h₁ (y : Fin b) : ((wedgeIncl ![a, b] 1 ≫ eqToHom (wedge_obj_pair a b)).hom.toFun
      (Fin.succ y) : Fin (a + b + 1)).val = a + y + 1 := (h 1 y).trans (by simp)
  have hl {j : Fin (a + b + 1)} {v : ℕ} (hj : j.val = v) :
      ((SegalGamma.collapseLeft a b).hom.toFun j : Fin (a + 1)).val = if v ≤ a then v else 0 := by
    subst hj
    change (if h : j.val ≤ a then ⟨j.val, Nat.lt_succ_of_le h⟩ else 0 : Fin (a + 1)).val = _
    split_ifs <;> rfl
  have hr {j : Fin (a + b + 1)} {v : ℕ} (hj : j.val = v) :
      ((SegalGamma.collapseRight a b).hom.toFun j : Fin (b + 1)).val =
        if a < v then v - a else 0 := by
    subst hj
    change (if a < j.val then ⟨j.val - a, by omega⟩ else 0 : Fin (b + 1)).val = _
    split_ifs <;> rfl
  have h0 (i : Fin 2) : (wedgeIncl ![a, b] i ≫ eqToHom (wedge_obj_pair a b)).hom.toFun
      (0 : Fin (![a, b] i + 1)) = (0 : Fin (a + b + 1)) :=
    (wedgeIncl ![a, b] i ≫ eqToHom (wedge_obj_pair a b)).hom.map_point
  refine ⟨Fin.cases ?_ fun y => ?_, Fin.cases ?_ fun y => ?_, Fin.cases ?_ fun y => ?_,
    Fin.cases ?_ fun y => ?_⟩
  · exact Fin.ext (hl (congrArg Fin.val (h0 0)))
  · exact Fin.ext ((hl (h₀ y)).trans (if_pos y.2))
  · exact Fin.ext (hl (congrArg Fin.val (h0 1)))
  · exact Fin.ext ((hl (h₁ y)).trans (if_neg (by omega)))
  · exact Fin.ext (hr (congrArg Fin.val (h0 0)))
  · exact Fin.ext ((hr (h₀ y)).trans (if_neg (by omega)))
  · exact Fin.ext (hr (congrArg Fin.val (h0 1)))
  · exact Fin.ext ((hr (h₁ y)).trans ((if_pos (by omega)).trans (by rw [Fin.val_succ]; omega)))

/-- The unit of the adjunction at a family consists of the inclusions of the members, and its counit
at `⟨n⟩`, the fold map, is the identity on each of the copies of `⟨n⟩`. -/
theorem wedgeAdjunction_unit_counit (m : Fin k → SegalGamma) (n : SegalGamma) (i : Fin k) :
    (wedgeAdjunction k).unit.app m i = wedgeIncl m i ∧
      wedgeIncl (fun _ => n) i ≫ (wedgeAdjunction k).counit.app n = 𝟙 n :=
  ⟨Category.comp_id (wedgeIncl m i),
    wedgeIncl_comp_wedgeHomEquiv_symm (fun _ => n) n (fun _ => 𝟙 n) i⟩

end Published2.SegalGamma.WedgeTests
