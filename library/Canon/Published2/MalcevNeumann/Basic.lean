import Mathlib.Algebra.BigOperators.Finprod
import Canon.Lemmas.Links2.MalcevNeumann.Support
import Canon.Published2.MalcevNeumann.Series

/-!
# The ring of Malcev–Neumann series

The Malcev–Neumann series of a bi-ordered group form a ring. The coefficients form a subring, as
the multiples of the neutral element, and the elements of the group are units.

## See more

* A. I. Malcev, *On the embedding of group algebras in division algebras*, 1948.
* B. H. Neumann, *On ordered division rings*, Trans. Amer. Math. Soc. 66 (1949).
-/

namespace Published2.MalcevNeumann

open Function

variable {G : Type*} [Group G] {r : G → G → Prop} {h : Group.IsBiOrdering r} {k : Type*} [Ring k]

instance : Zero (Series h k) :=
  ⟨⟨0, by simp⟩⟩

instance : Add (Series h k) :=
  ⟨fun x y => ⟨x.coeff + y.coeff, by
    have := h.1.1
    exact (x.wellFoundedOn_support.union y.wellFoundedOn_support).subset (support_add _ _)⟩⟩

instance : Neg (Series h k) :=
  ⟨fun x => ⟨-x.coeff, by simpa using x.wellFoundedOn_support⟩⟩

instance : Sub (Series h k) :=
  ⟨fun x y => ⟨x.coeff - y.coeff, by
    have := h.1.1
    exact (x.wellFoundedOn_support.union y.wellFoundedOn_support).subset (support_sub _ _)⟩⟩

instance (R : Type*) [SMulZeroClass R k] : SMul R (Series h k) :=
  ⟨fun c x => ⟨c • x.coeff, x.wellFoundedOn_support.subset (support_const_smul_subset _ _)⟩⟩

/-- The sum is taken coefficient by coefficient. -/
instance : AddCommGroup (Series h k) :=
  Injective.addCommGroup Series.coeff (fun _ _ => Series.ext) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- The series with one term. -/
private noncomputable def single (h : Group.IsBiOrdering r) (g : G) (a : k) : Series h k :=
  ⟨Set.indicator {g} fun _ => a, by
    have := h.1.1
    exact (Set.finite_singleton g).wellFoundedOn.subset Set.support_indicator_subset⟩

noncomputable instance : One (Series h k) :=
  ⟨single h 1 1⟩

open scoped Pointwise in
/-- The coefficient of `g` in a product is the sum of the products of the coefficients of `a` and
`b` over all factorisations `g = a * b`; finitely many of them are nonzero. -/
noncomputable instance : Mul (Series h k) :=
  ⟨fun x y => ⟨fun g => ∑ᶠ a, x.coeff a * y.coeff (a⁻¹ * g),
    (wellFoundedOn_mul h x.wellFoundedOn_support y.wellFoundedOn_support).subset fun g hg => by
      obtain ⟨a, ha⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hg)
      exact ⟨a, left_ne_zero_of_mul ha, _, right_ne_zero_of_mul ha, mul_inv_cancel_left a g⟩⟩⟩

private theorem hasFiniteSupport_mul (x y : Series h k) (g : G) :
    HasFiniteSupport fun a => x.coeff a * y.coeff (a⁻¹ * g) :=
  (finite_of_wellFoundedOn h x.wellFoundedOn_support y.wellFoundedOn_support g).subset
    fun _ ha => ⟨left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩

open scoped Pointwise in
private theorem series_mul_assoc (x y z : Series h k) : x * y * z = x * (y * z) := by
  ext g
  set F : G × G → k := fun p => x.coeff p.1 * y.coeff (p.1⁻¹ * p.2) * z.coeff (p.2⁻¹ * g) with hF
  have fin : HasFiniteSupport F := by
    refine ((finite_of_wellFoundedOn h (wellFoundedOn_mul h x.wellFoundedOn_support
      y.wellFoundedOn_support) z.wellFoundedOn_support g).biUnion fun c _ =>
      (finite_of_wellFoundedOn h x.wellFoundedOn_support y.wellFoundedOn_support c).image
        (·, c)).subset fun p hp => ?_
    have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
    exact Set.mem_biUnion (x := p.2) ⟨⟨p.1, h₁, _, h₂, mul_inv_cancel_left p.1 p.2⟩,
      right_ne_zero_of_mul hp⟩ ⟨p.1, ⟨h₁, h₂⟩, rfl⟩
  calc (x * y * z).coeff g = ∑ᶠ c, ∑ᶠ a, F (a, c) :=
        finsum_congr fun c => finsum_mul' _ _ (hasFiniteSupport_mul x y c)
    _ = ∑ᶠ p : G × G, F p.swap :=
        (finsum_curry (fun p => F p.swap) (fin.preimage Prod.swap_injective.injOn)).symm
    _ = ∑ᶠ a, ∑ᶠ c, F (a, c) :=
        (finsum_comp_equiv (Equiv.prodComm G G)).trans (finsum_curry F fin)
    _ = (x * (y * z)).coeff g := finsum_congr fun a => by
        rw [← finsum_comp_equiv (Equiv.mulLeft a)]
        refine Eq.trans ?_ (mul_finsum' _ _ (hasFiniteSupport_mul y z (a⁻¹ * g))).symm
        simp [hF, mul_assoc]

private theorem coeff_single_mul (g : G) (a : k) (y : Series h k) (x : G) :
    (single h g a * y).coeff x = a * y.coeff (g⁻¹ * x) := by
  refine (finsum_eq_single _ g fun b hb => ?_).trans ?_
  · simp [single, hb]
  · simp [single]

private theorem coeff_mul_single (g : G) (a : k) (y : Series h k) (x : G) :
    (y * single h g a).coeff x = y.coeff (x * g⁻¹) * a := by
  refine (finsum_eq_single _ (x * g⁻¹) fun b hb => ?_).trans ?_
  · have : b⁻¹ * x ≠ g := fun e => hb (by simp [← e])
    simp [single, this]
  · simp [single]

noncomputable instance : Ring (Series h k) where
  __ : AddCommGroup (Series h k) := inferInstance
  mul_assoc := series_mul_assoc
  one_mul y := by ext x; exact (coeff_single_mul 1 1 y x).trans (by simp)
  mul_one y := by ext x; exact (coeff_mul_single 1 1 y x).trans (by simp)
  zero_mul y := by ext x; exact finsum_eq_zero_of_forall_eq_zero fun a => zero_mul _
  mul_zero y := by ext x; exact finsum_eq_zero_of_forall_eq_zero fun a => mul_zero _
  left_distrib x y z := by
    ext g
    refine Eq.trans ?_ (finsum_add_distrib (hasFiniteSupport_mul x y g)
      (hasFiniteSupport_mul x z g))
    exact finsum_congr fun a => mul_add _ _ _
  right_distrib x y z := by
    ext g
    refine Eq.trans ?_ (finsum_add_distrib (hasFiniteSupport_mul x z g)
      (hasFiniteSupport_mul y z g))
    exact finsum_congr fun a => add_mul _ _ _

private theorem single_mul_single (g g' : G) (a b : k) :
    single h g a * single h g' b = single h (g * g') (a * b) := by
  classical
  ext x
  rw [coeff_single_mul]
  simp [single, Pi.single_apply, inv_mul_eq_iff_eq_mul]

/-- The ring of coefficients in the ring of series: an element `a` is the series whose only term
is `a` times the neutral element of the group.

See more: standard textbooks -/
noncomputable def constant (h : Group.IsBiOrdering r) (k : Type*) [Ring k] : k →+* Series h k where
  toFun a := single h 1 a
  map_one' := rfl
  map_mul' a b := by simpa using (single_mul_single (h := h) 1 1 a b).symm
  map_zero' := by ext x; simp [single]; rfl
  map_add' a b := by ext x; exact congrFun (Set.indicator_add {1} (fun _ => a) fun _ => b) x

/-- The group in the units of the ring of series: an element `g` is the series whose only term is
`g`, with coefficient one.

See more: standard textbooks -/
noncomputable def ofGroup (h : Group.IsBiOrdering r) (k : Type*) [Ring k] : G →* (Series h k)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => single h g 1
      map_one' := rfl
      map_mul' := fun g g' => by simpa using (single_mul_single (h := h) (k := k) g g' 1 1).symm }

end Published2.MalcevNeumann
