/-
Cohomology classes of a categorical group pulled back to a group.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.DiscreteSimplex
import Canon.Lemmas.GroupCohomology.TrivialCup
import Canon.TensorCat.Picard.ClassifyingCohomology

/-!
# The pullback `L^* : Hⁿ(BK, A) → Hⁿ(G, A)` along a monoidal functor

A monoidal functor `F : K → K'` of categorical groups is a map `BF : BK → BK'` of classifying
spaces, and induces a map of their cohomology groups.  A group `G` is a categorical group whose only
morphisms are identities, and the cohomology of `BG` is group cohomology.

* `FurtherTheory.FourthInvariant.Simplex.map F`: the map `BF` on the simplices of the nerves.
* `FurtherTheory.FourthInvariant.classifyingCohomology.map F A n`: the map induced in cohomology.
* `FurtherTheory.FourthInvariant.discreteCohomologyEquiv A G n`: the isomorphism of the cohomology
  of `BG` with that of `G`.
* `FurtherTheory.FourthInvariant.kInvariantPullback L`: for a functor `L : G → K` the composite of
  the two, which sends the k-invariant of `Aut^br(C)` to the fourth obstruction of `L`.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory groupCohomology Functor.LaxMonoidal

universe w v u t v' u'

section Map

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]
  {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [IsCategoricalGroup K']
  (F : MonoidalFunctor K K')

/-- The image of a simplex of `BK` under the map `BF : BK → BK'` of a monoidal functor `F`: the
values of `F` on the edges, and on a triangle the tensorator of `F` followed by the value of `F`. -/
def Simplex.map {ι : Type} [Preorder ι] (x : Simplex K ι) : Simplex K' ι where
  edge i j p := F.obj (x.edge i j p)
  triangle p q := μ F.toFunctor _ _ ≫ F.map (x.triangle p q)
  triangle_assoc p q r := by
    have h := congrArg F.map (x.triangle_assoc p q r)
    simp only [Functor.map_comp] at h
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, μ_natural_left_assoc,
      μ_natural_right_assoc]
    rw [h, associativity_assoc]
  exists_unit i := by
    obtain ⟨U, hU⟩ := x.exists_unit i
    refine ⟨F.mapIso U ≪≫ (Functor.Monoidal.εIso F.toFunctor).symm, ?_⟩
    have h := congrArg F.map hU
    simp only [Functor.map_comp] at h
    have hε : ε F.toFunctor ≫ (Functor.Monoidal.εIso F.toFunctor).inv = 𝟙 _ :=
      (Functor.Monoidal.εIso F.toFunctor).hom_inv_id
    have : IsIso (ε F.toFunctor) := (Functor.Monoidal.εIso F.toFunctor).isIso_hom
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.symm_hom, reassoc_of% h]
    rw [← tensorHom_comp_tensorHom_assoc, ← μ_natural_assoc]
    congr 1
    rw [← cancel_epi (ε F.toFunctor ▷ F.obj (𝟙_ K)), ← left_unitality_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hε,
      id_whiskerRight, Category.id_comp, leftUnitor_naturality]

variable (A : Type w) [AddCommGroup A] (n : ℕ)

/-- A cochain of `BK'` pulled back to `BK`: its values at the images of the simplices. -/
def cochainPullback : Cochain K' A n →+ Cochain K A n :=
  AddMonoidHom.mk' (fun c x => c (Simplex.map F x)) fun _ _ => rfl

/-- The **map induced in cohomology** `F^* : Hⁿ(BK', A) → Hⁿ(BK, A)` by a monoidal functor
`F : K → K'` of categorical groups, that is, by the map `BF : BK → BK'` of classifying spaces: the
class of a cocycle of `BK'` goes to that of its values at the images of the simplices of `BK`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.28.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 73.13(1); Cohen, Bundles, Manifolds,
and Homotopy, Definition 5.8
Convention: `BF` is the map of the nerves, which sends an edge to its value under `F` and a triangle to the tensorator of `F` followed by its value; the coefficients `A` are trivial. -/
def classifyingCohomology.map : classifyingCohomology K' A n →+ classifyingCohomology K A n :=
  QuotientAddGroup.map _ _
    (((cochainPullback F A n).comp (coboundary K' A n).ker.subtype).codRestrict
      (coboundary K A n).ker fun c => congrArg (cochainPullback F A (n + 1)) c.2)
    fun c hc => by
      cases n with
      | zero => exact congrArg (cochainPullback F A 0) (AddSubgroup.mem_bot.1 hc)
      | succ n =>
        obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.1 hc
        exact ⟨cochainPullback F A n b, congrArg (cochainPullback F A (n + 1)) hb⟩

end Map

section Group

/-- A group is a categorical group whose only morphisms are identities. -/
instance (G : Type*) [Group G] : IsCategoricalGroup (Discrete G) :=
  isCategoricalGroup_discrete G

/-- The simplex of `BG` with vertices `P`: the element `(P i)⁻¹ P j` on the edge from `i` to `j`. -/
def discreteSimplex {G : Type*} [Group G] {ι : Type} [Preorder ι] (P : ι → G) :
    Simplex (Discrete G) ι where
  edge i j _ := ⟨(P i)⁻¹ * P j⟩
  triangle _ _ := Discrete.eqToHom (by change _ * _ * (_ * _) = _; group)
  triangle_assoc _ _ _ := Subsingleton.elim _ _
  exists_unit i := ⟨Discrete.eqToIso (inv_mul_cancel (P i)), Subsingleton.elim _ _⟩

variable {K : Type u} [Category.{max v u} K] [MonoidalCategory K] [IsCategoricalGroup K]
  {A : Type w} [AddCommGroup A] {G : Type (max w t)} [Group G]

variable (A G) in
/-- The trivial coefficients `A` of a group `G`, in the universe of `G`. -/
abbrev trivialModule : Rep.{max w t} (ULift.{max w t} ℤ) G :=
  Rep.trivial (ULift.{max w t} ℤ) G (ULift.{t} A)

/-- The inhomogeneous cochain of `G` that a cochain of `BG` gives: its value at `(g₁, …, gₙ)` is
that at the simplex with vertices `1, g₁, g₁ g₂, …`. -/
def barCochain {n : ℕ} (c : Cochain (Discrete G) A n) : (Fin n → G) → trivialModule.{w, t} A G :=
  fun g => ULift.up (c (discreteSimplex (Fin.partialProd g)))

/-- Passing from `BG` to inhomogeneous cochains commutes with the coboundaries. -/
theorem d_barCochain {n : ℕ} (c : Cochain (Discrete G) A n) :
    inhomogeneousCochains.d (trivialModule.{w, t} A G) n (barCochain.{w, t} c) =
      barCochain.{w, t} (coboundary (Discrete G) A n c) := by
  funext g
  have h₀ : discreteSimplex (Fin.partialProd fun i => g i.succ) =
      (classifyingSSet (Discrete G)).δ 0 (discreteSimplex (Fin.partialProd g)) :=
    simplex_discrete_ext fun i j _ => by
      change _ = (Fin.partialProd g ((0 : Fin (n + 2)).succAbove i))⁻¹ *
        Fin.partialProd g ((0 : Fin (n + 2)).succAbove j)
      rw [Fin.zero_succAbove, Fin.zero_succAbove, Fin.partialProd_succ', Fin.partialProd_succ']
      simp only [discreteSimplex, Fin.tail_def]
      group
  have hj : ∀ j : Fin (n + 1), discreteSimplex (Fin.partialProd (j.contractNth (· * ·) g)) =
      (classifyingSSet (Discrete G)).δ j.succ (discreteSimplex (Fin.partialProd g)) := fun j => by
    rw [Fin.partialProd_contractNth]
    rfl
  erw [inhomogeneousCochains.d_hom_apply]
  simp only [barCochain, coboundary, AddMonoidHom.mk'_apply]
  rw [Fin.sum_univ_succ (f := fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ) •
    c ((classifyingSSet (Discrete G)).δ i (discreteSimplex (Fin.partialProd g))))]
  apply ULift.down_injective
  simp only [h₀, hj, Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  refine ULift.add_down.trans (congrArg₂ (· + ·) rfl ?_)
  exact map_sum (AddEquiv.ulift (α := A)) _ _

/-- The map `Hⁿ(BG, A) → Hⁿ(G, A)`: the class of the inhomogeneous cocycle of a cocycle of `BG`. -/
def barClass (n : ℕ) :
    classifyingCohomology (Discrete G) A n →+ groupCohomology (trivialModule.{w, t} A G) n :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun c => π (trivialModule.{w, t} A G) n (cocyclesMk (barCochain.{w, t} c.1)
        (by rw [d_barCochain, AddMonoidHom.mem_ker.1 c.2]; rfl)))
      fun a b => by
        rw [← map_add]
        refine congrArg _ ((ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance ?_)
        rw [map_add, iCocycles_mk, iCocycles_mk, iCocycles_mk]
        rfl)
    fun c hc => by
      cases n with
      | zero =>
        obtain rfl : c = 0 := Subtype.ext (AddSubgroup.mem_bot.1 hc)
        exact map_zero _
      | succ n =>
        obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.1 hc
        refine (TrivialCup.π_eq_zero_iff _).2 ?_
        rw [CochainComplex.prev_nat_succ]
        refine ⟨barCochain b, (ModuleCat.mono_iff_injective (iCocycles _ (n + 1))).1
          inferInstance ?_⟩
        rw [iCocycles_mk]
        refine (ConcreteCategory.congr_hom
          ((inhomogeneousCochains (trivialModule.{w, t} A G)).toCycles_i n (n + 1)) _).trans ?_
        rw [inhomogeneousCochains.d_def, d_barCochain, hb]
        rfl

/-- Every inhomogeneous cochain of `G` comes from just one cochain of `BG`. -/
theorem bijective_barCochain (n : ℕ) :
    Function.Bijective (barCochain.{w, t} (A := A) (G := G) (n := n)) :=
  Function.bijective_iff_has_inverse.2 ⟨fun f x => (f (barEquiv n x)).down,
    fun c => funext fun x => congrArg c
      (simplex_discrete_ext fun _ _ p => (edge_eq_partialProd x p).symm),
    fun f => funext fun v => congrArg f ((barEquiv n).apply_symm_apply v)⟩

/-- Every class of `G` comes from just one class of `BG`. -/
theorem bijective_barClass (n : ℕ) :
    Function.Bijective (barClass.{w, t} (A := A) (G := G) n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    refine (QuotientAddGroup.eq_zero_iff c).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
    obtain ⟨m, hm, h, hh⟩ : ∃ m, m = (ComplexShape.up ℕ).prev n ∧ ∃ h,
        (inhomogeneousCochains (trivialModule.{w, t} A G)).d m n h = barCochain.{w, t} c.1 := by
      obtain ⟨h, hh⟩ := (TrivialCup.π_eq_zero_iff _).1 hx
      exact ⟨_, rfl, h, (ConcreteCategory.congr_hom (HomologicalComplex.toCycles_i _ _ n)
        h).symm.trans ((congrArg (iCocycles _ n) hh).trans (iCocycles_mk _ _))⟩
    cases n with
    | zero =>
      rw [HomologicalComplex.shape _ _ _ (by simp)] at hh
      exact AddSubgroup.mem_bot.2 ((bijective_barCochain.{w, t} 0).1 hh.symm)
    | succ n =>
      obtain rfl : m = n := hm.trans (CochainComplex.prev_nat_succ n)
      obtain ⟨b, rfl⟩ := (bijective_barCochain.{w, t} m).2 h
      rw [inhomogeneousCochains.d_def, d_barCochain] at hh
      exact AddMonoidHom.mem_range.2 ⟨b, (bijective_barCochain.{w, t} (m + 1)).1 hh⟩
  · induction x using groupCohomology_induction_on with | h z => ?_
    obtain ⟨c, hc⟩ := (bijective_barCochain.{w, t} n).2 (iCocycles _ n z)
    refine ⟨classifyingCohomology.mk ⟨c, AddMonoidHom.mem_ker.2
      ((bijective_barCochain.{w, t} (n + 1)).1 ?_)⟩, congrArg (π (trivialModule.{w, t} A G) n)
        ((ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance ?_)⟩
    · rw [← d_barCochain, hc, TrivialCup.d_iCocycles]
      rfl
    · rw [iCocycles_mk]
      exact hc

variable (A G) in
/-- **The cohomology of the classifying space `BG` is that of the group `G`**: the isomorphism
`Hⁿ(BG, A) ≅ Hⁿ(G, A)` that sends the class of a cocycle of `BG` to that of the inhomogeneous
cocycle whose value at `(g₁, …, gₙ)` is its value at the simplex with vertices `1, g₁, g₁ g₂, …`.

See more: freed-quinn-finite-gauge-group p.18
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.274.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 52 (after Corollary 52.2);
Lecture 59 (Bπ is a K(π,1)); Snowden, Math 776: Group cohomology; Löh, Group Cohomology & Bounded
Cohomology, 1.3
Convention: `BG` is the nerve of `G`, a categorical group with no morphisms but identities; classes of `G` are those of inhomogeneous cocycles; the coefficients `A` are trivial. -/
def discreteCohomologyEquiv (n : ℕ) :
    classifyingCohomology (Discrete G) A n ≃+
      groupCohomology (Rep.trivial (ULift.{max w t} ℤ) G (ULift.{t} A)) n :=
  AddEquiv.ofBijective (barClass n) (bijective_barClass n)

variable (L : MonoidalFunctor (Discrete G) K)

/-- The **map induced in cohomology** `L^* : Hⁿ(BK, A) → Hⁿ(BG, A) ≅ Hⁿ(G, A)` by a monoidal functor
`L : G → K` from a group to a categorical group, that is, by the map `BL : BG → BK` of classifying
spaces: a cochain of `BK` is evaluated at the images of the simplices of `BG`, whose edges are the
values of `L` and whose triangles are its tensorators.  Along a lift `L : G → Aut^br(C)` the
k-invariant `k₄ ∈ H⁴(BAut^br(C), k^×)` goes to the fourth obstruction of `L`.  The obstruction
`ρ^*(φ(C))` to a lift of a homomorphism `ρ : G → π₁(C)`, `IsCategoricalGroup.obstructionClass`, is
the same pullback along `ρ`, with the coefficients `π₂(C)` on which `π₁(C)` acts
(`PullbackSanity.localPullback_eq`).

See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 73.13(1); Cohen, Bundles, Manifolds,
and Homotopy, Definition 5.8
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.274.
See more: Freed, Bordism: old and new
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.28.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 73.13(1) ;
bbcw-symmetry-fractionalization-defects p.163
Convention: `U(1)` is replaced by `k^×`; classes of `BG` are those of inhomogeneous cochains of `G`, whose value at `(g₁, …, gₙ)` is that at the simplex with vertices `1, g₁, g₁ g₂, …`; classifying spaces are nerves, with trivial coefficients `A`. For `K = π₁(C)` acting trivially on `A = π₂(C)` it is `ρ^*`. -/
def kInvariantPullback {n : ℕ} :
    classifyingCohomology K A n →+
      groupCohomology (Rep.trivial (ULift.{max w t} ℤ) G (ULift.{t} A)) n :=
  (discreteCohomologyEquiv A G n).toAddMonoidHom.comp (classifyingCohomology.map L A n)

end Group

end FurtherTheory.FourthInvariant

end
