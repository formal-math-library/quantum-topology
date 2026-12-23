/-
The spine of both arcs of the twist.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistScalar
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistTurns
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceTables

/-!
# The union of the spines of the twist

On a surface cut through the two arcs of the twist the two circles and the two arcs are four
paths with the turns of the twist.  So the functionals of two bands of one shape along the inner
circle, the outer circle and either arc differ by the inverse twist of the colour of the outgoing
disc.

## Main results

* `ShortProofs.TuraevViroExtended.IsTwistOrdered.exists_twistTurns`: the four paths.
* `ShortProofs.TuraevViroExtended.IsTwistOrdered.bandFunctional_eq_mul`: the two functionals.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces ShortProofs.TuraevViroExtended
open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {S : BordismB circle circle} {κ : Type} {q : κ → (circle.sum circle.reverse).carrier}
  {γ : Fin 2 → ℝ → S.bendIn.carrier} {n : ℕ} {hN : 2 < n + 1}
  {U : SurfaceTriangulation false S.bendIn q}
  {φ : Fin (2 * (n + 1)) → Fin U.triangulation.numVertices}
  {v : Fin 2 → ℕ → Fin U.triangulation.numVertices} {p : Fin U.triangulation.numVertices → ℂ}

/-- **The four paths of the spine of both arcs.**  The inner circle is read backwards, the outer
one forwards and the arcs from the inner marked point. -/
theorem IsTwistOrdered.exists_twistTurns (hord : IsTwistOrdered p hN φ v)
    (hcut : IsCutThrough U annulusLoops γ (n + 1) φ v)
    (hap : IsApart φ v (fun _ => 1) fun _ => 0) (hstr : IsStraight U.triangulation p)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c)) :
    ∃ P : Fin 4 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (∀ a, (P 0 a).1 =
          (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
        (P 1 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
        (P 2 a).1 = (v 0 a, v 0 (a + 1)) ∧ (P 3 a).1 = (v 1 a, v 1 (a + 1))) ∧
      IsTwistTurns U.closure.toMap (spineEdges U φ v Finset.univ) P := by
  set Γ := spineEdges U φ v Finset.univ
  choose cd hcd using hcut.exists_circle_dart
  have had := fun (i : Fin 2) (a : Fin (n + 1)) => hcut.exists_arc_dart i a.2
  choose ad had using had
  let P : Fin 4 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart :=
    ![fun a => (cd 1 a.rev).swap, cd 0, ad 0, ad 1]
  have hP₀ : ∀ a, (P 0 a).1 =
      (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) :=
    fun a => congrArg Prod.swap (hcd 1 a.rev)
  have hP₁ : ∀ a, (P 1 a).1 =
      (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) := fun a => hcd 0 a
  have hP₂ : ∀ a, (P 2 a).1 = (v 0 a, v 0 (a + 1)) := fun a => had 0 a
  have hP₃ : ∀ a, (P 3 a).1 = (v 1 a, v 1 (a + 1)) := fun a => had 1 a
  refine ⟨P, fun a => ⟨hP₀ a, hP₁ a, hP₂ a, hP₃ a⟩, ?_⟩
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  have hloop : ∀ {j j' : Fin 2} {a a' : Fin (n + 1)},
      φ (finProdFinEquiv (j, a)) = φ (finProdFinEquiv (j', a')) → j = j' ∧ a = a' :=
    fun e => hcut.eq_of_circle_eq e
  have hs : ∀ b : Fin n, stepSucc b.castSucc = b.succ := fun b =>
    Fin.ext (Nat.mod_eq_of_lt (show (b : ℕ) + 1 < n + 1 by omega))
  have hsl : stepSucc (Fin.last n) = (0 : Fin (n + 1)) := Fin.ext (Nat.mod_self _)
  have hfst : stepFirst hN = (0 : Fin (n + 1)) := rfl
  have hlast : stepLast hN = Fin.last n := Fin.ext (Nat.add_sub_cancel n 1)
  have hmemP : ∀ i a, (P i a).edge ∈ Γ := fun i a => edge_mem_spineEdges.2 (by
    fin_cases i
    exacts [Or.inl ⟨1, a.rev, Or.inr (hP₀ a)⟩, Or.inl ⟨0, a, Or.inl (hP₁ a)⟩,
      Or.inr ⟨0, Finset.mem_univ _, a, a.2, Or.inl (hP₂ a)⟩,
      Or.inr ⟨1, Finset.mem_univ _, a, a.2, Or.inl (hP₃ a)⟩])
  have hedge : ∀ d, U.closure.toMap.edge (U.closure.toMap.flip d) = U.closure.toMap.edge d :=
    fun d => U.closure.toMap.edge_flip_eq d
  -- the eight turns at the two marked points
  obtain ⟨c₁, l, r₁, c₁', c₀, l', r₀, c₀', ⟨hc₁, hl, hr₁, hc₁'⟩, ⟨hc₀, hl', hr₀, hc₀'⟩, -,
    ⟨T₁, T₂, T₃, T₄⟩, T₅, T₆, T₇, T₈⟩ := hord.exists_table hN hcut hap hstr hP
  rw [hfst, hlast] at hc₁ hc₀'
  rw [hfst] at hl hr₁ hc₁' hc₀ hl' hr₀
  simp only [Nat.add_sub_cancel] at hl' hr₀
  have hst : ∀ i, v i 0 = φ (finProdFinEquiv (1, (0 : Fin (n + 1)))) := fun i =>
    hap.start i n.succ_pos
  have hfin : ∀ i, v i (n + 1) = φ (finProdFinEquiv (0, (0 : Fin (n + 1)))) := fun i =>
    hap.finish i n.succ_pos
  obtain rfl : c₁ = P 0 0 := Subtype.ext (by rw [hc₁, hP₀, Fin.rev_zero, hsl])
  obtain rfl : l = P 2 0 := Subtype.ext (by rw [hl, hP₂, Fin.val_zero, hst])
  obtain rfl : r₁ = P 3 0 := Subtype.ext (by rw [hr₁, hP₃, Fin.val_zero, hst])
  obtain rfl : c₁' = U.closure.toMap.flip (P 0 (Fin.last n)) :=
    Subtype.ext (by rw [hc₁', hswap, hP₀, Fin.rev_last, Prod.swap_prod_mk])
  obtain rfl : c₀ = P 1 0 := Subtype.ext (by rw [hc₀, hP₁])
  obtain rfl : l' = U.closure.toMap.flip (P 2 (Fin.last n)) :=
    Subtype.ext (by rw [hl', hswap, hP₂, Fin.val_last, Prod.swap_prod_mk, hfin])
  obtain rfl : r₀ = U.closure.toMap.flip (P 3 (Fin.last n)) :=
    Subtype.ext (by rw [hr₀, hswap, hP₃, Fin.val_last, Prod.swap_prod_mk, hfin])
  obtain rfl : c₀' = U.closure.toMap.flip (P 1 (Fin.last n)) :=
    Subtype.ext (by rw [hc₀', hswap, hP₁, Prod.swap_prod_mk, hsl])
  -- inside the paths
  have hinner : ∀ i (a : Fin n),
      (∀ j, (P i a.succ).1.1 ≠ φ (finProdFinEquiv (j, (0 : Fin (n + 1))))) ∧
      (P i a.castSucc).1.2 = (P i a.succ).1.1 ∧
      (P i a.castSucc).1.1 ≠ (P i a.succ).1.2 := fun i a => by
    have harc : ∀ i' : Fin 2,
        (∀ j, v i' (a + 1) ≠ φ (finProdFinEquiv (j, (0 : Fin (n + 1))))) ∧
          v i' (a : ℕ) ≠ v i' (a + 1 + 1) := fun i' => by
      refine ⟨fun j e => hap.notMem_range i' (a + 1) (Nat.succ_pos _) (by omega) ⟨_, e.symm⟩,
        fun e => ?_⟩
      rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
      · have := (hap.eq_of_eq i' i' (a + 1 + 1) a (by omega) (by omega) (by omega) e.symm).2
        omega
      · have := (hap.eq_of_eq i' i' a (a + 1 + 1) h0 (by omega) (by omega) e).2
        omega
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    · rw [hP₀, hP₀, Fin.rev_castSucc, Fin.rev_succ, hs]
      exact ⟨fun j e => Fin.succ_ne_zero _ (hloop e).2, rfl,
        fun e => Surfaces.stepSucc_stepSucc_ne hN a.rev.castSucc
          ((congrArg stepSucc (hs a.rev)).trans (hloop e).2)⟩
    · rw [hP₁, hP₁, hs]
      exact ⟨fun j e => Fin.succ_ne_zero _ (hloop e).2, rfl,
        fun e => Surfaces.stepSucc_stepSucc_ne hN a.castSucc
          ((congrArg stepSucc (hs a)).trans (hloop e).2.symm)⟩
    · rw [hP₂, hP₂, Fin.val_succ, Fin.val_castSucc]
      exact ⟨(harc 0).1, rfl, (harc 0).2⟩
    · rw [hP₃, hP₃, Fin.val_succ, Fin.val_castSucc]
      exact ⟨(harc 1).1, rfl, (harc 1).2⟩
  -- distinct steps
  have hcirc : ∀ {j j' : Fin 2} {a a' : Fin (n + 1)}, (cd j a).edge = (cd j' a').edge →
      j = j' ∧ a = a' := fun {j j' a a'} e => by
    rcases (PreAbstractSimplicialComplex.Dart.edge_eq_iff _ _).1 e with e | e <;>
      have e₁ := congrArg Subtype.val e
    · rw [hcd, hcd, Prod.ext_iff] at e₁
      exact (hloop e₁.1.symm).imp id id
    · rw [show ((cd j a).swap).1 = (cd j a).1.swap from rfl, hcd, hcd, Prod.swap_prod_mk,
        Prod.ext_iff] at e₁
      exact absurd ((congrArg stepSucc (hloop e₁.1).2).symm.trans (hloop e₁.2).2)
        (Surfaces.stepSucc_stepSucc_ne hN a)
  have harc : ∀ {i i' : Fin 2} {a a' : Fin (n + 1)}, (ad i a).edge = (ad i' a').edge →
      i = i' ∧ a = a' := fun {i i' a a'} e => by
    rcases (PreAbstractSimplicialComplex.Dart.edge_eq_iff _ _).1 e with e | e <;>
      have e₁ := congrArg Subtype.val e
    · rw [had, had, Prod.ext_iff] at e₁
      rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
      · exact (hap.eq_of_eq i i' (a + 1) (a' + 1) (by omega) (by omega) a'.2 e₁.2.symm).imp id
          fun h' => Fin.ext (by omega)
      · exact (hap.eq_of_eq i i' a a' h a.2 a'.2.le e₁.1.symm).imp id Fin.ext
    · rw [show ((ad i a).swap).1 = (ad i a).1.swap from rfl, had, had, Prod.swap_prod_mk,
        Prod.ext_iff] at e₁
      obtain ⟨e₁, e₂⟩ := e₁
      exfalso
      rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
      · obtain ⟨rfl, k₁⟩ := hap.eq_of_eq i i' (a + 1) a' (by omega) (by omega) a'.2.le e₁.symm
        have := (hap.eq_of_eq i i a' (a + 1) (by omega) a'.2 (by omega) e₁).2
        rcases lt_or_ge ((a' : ℕ) + 1) (n + 1) with h' | h'
        · have := (hap.eq_of_eq i i (a' + 1) a (Nat.succ_pos _) h' a.2.le e₂).2
          omega
        · omega
      · obtain ⟨rfl, k₁⟩ := hap.eq_of_eq i i' a (a' + 1) h a.2 a'.2 e₂.symm
        rcases Nat.eq_zero_or_pos (a' : ℕ) with h' | h'
        · have := (hap.eq_of_eq i i (a + 1) a' (by omega) (by omega) (by omega) e₁.symm).2
          omega
        · have := (hap.eq_of_eq i i a' (a + 1) h' a'.2 a.2 e₁).2
          omega
  have hmix : ∀ {j i : Fin 2} {a a' : Fin (n + 1)}, (cd j a).edge ≠ (ad i a').edge :=
    fun {j i a a'} e => by
      have hmem : v i a' ∈ range φ ∧ v i (a' + 1) ∈ range φ := by
        rcases (PreAbstractSimplicialComplex.Dart.edge_eq_iff _ _).1 e with e | e <;>
          have e₁ := congrArg Subtype.val e
        · rw [had, hcd, Prod.ext_iff] at e₁
          exact ⟨⟨_, e₁.1.symm⟩, ⟨_, e₁.2.symm⟩⟩
        · rw [show ((cd j a).swap).1 = (cd j a).1.swap from rfl, had, hcd, Prod.swap_prod_mk,
            Prod.ext_iff] at e₁
          exact ⟨⟨_, e₁.1.symm⟩, ⟨_, e₁.2.symm⟩⟩
      rcases Nat.eq_zero_or_pos (a' : ℕ) with h | h
      · exact hap.notMem_range i _ (Nat.succ_pos _) (by omega) hmem.2
      · exact hap.notMem_range i _ h a'.2 hmem.1
  have hPinj : ∀ {i j : Fin 4} {a b : Fin (n + 1)}, (P i a).edge = (P j b).edge →
      i = j ∧ a = b := fun {i j a b} e => by
    have hedge' : ∀ i a, (P i a).edge = ![(cd 1 a.rev).edge, (cd 0 a).edge, (ad 0 a).edge,
        (ad 1 a).edge] i := fun i a => by
      fin_cases i <;> first | rfl | exact hedge _
    rw [hedge', hedge'] at e
    fin_cases i <;> fin_cases j <;> simp at e ⊢ <;>
      first
        | exact absurd e hmix
        | exact absurd e.symm hmix
        | simpa using harc e
        | simpa using hcirc e
  refine
    { injective := fun ⟨i, a, s⟩ ⟨j, b, s'⟩ e => ?_
      edge_mem := fun d => ⟨fun hd => ?_, fun ⟨i, a, hd⟩ => ?_⟩
      inner := fun i a => ?_
      next_first := ⟨T₁, T₂, T₃, T₄⟩
      next_second := ⟨T₅, T₆, T₇, T₈⟩ }
  · have e' := congrArg U.closure.toMap.edge e
    obtain ⟨rfl, rfl⟩ := hPinj (i := i) (j := j) (a := a) (b := b) (by
      show U.closure.toMap.edge (P i a) = U.closure.toMap.edge (P j b)
      cases s <;> cases s' <;> simpa only [cond_true, cond_false, hedge] using e')
    cases s <;> cases s' <;> simp only [cond_true, cond_false] at e
    exacts [rfl, absurd e (U.closure.toMap.flip_ne _), absurd e.symm (U.closure.toMap.flip_ne _),
      rfl]
  · have hor : ∀ i a, d.1 = (P i a).1 ∨ d.1 = (P i a).1.swap →
        ∃ i a, d = P i a ∨ d = U.closure.toMap.flip (P i a) := fun i a e =>
      ⟨i, a, e.imp (fun e => Subtype.ext e) fun e => Subtype.ext e⟩
    rcases edge_mem_spineEdges.1 hd with ⟨j, a, e⟩ | ⟨i, -, a, ha, e⟩
    · fin_cases j
      · exact hor 1 a (by rw [hP₁, Prod.swap_prod_mk]; exact e)
      · exact hor 0 a.rev (by rw [hP₀, Fin.rev_rev, Prod.swap_prod_mk]; exact e.symm)
    · fin_cases i
      · exact hor 2 ⟨a, ha⟩ (by rw [hP₂, Prod.swap_prod_mk]; exact e)
      · exact hor 3 ⟨a, ha⟩ (by rw [hP₃, Prod.swap_prod_mk]; exact e)
  · rcases hd with rfl | rfl
    exacts [hmemP i a, (hedge _).symm ▸ hmemP i a]
  · obtain ⟨hmark, he, hne⟩ := hinner i a
    have hflip : (U.closure.toMap.flip (P i a.castSucc)).edge ∈ Γ := by
      rw [show (U.closure.toMap.flip (P i a.castSucc)).edge = (P i a.castSucc).edge from hedge _]
      exact hmemP i a.castSucc
    have hdiff : P i a.succ ≠ U.closure.toMap.flip (P i a.castSucc) := fun e => hne
      (((congrArg (fun d => d.1.2) e).trans rfl).symm)
    refine ⟨hcut.isTurn_pair hap hN hstr hP hflip (hmemP i a.succ) he.symm hdiff fun j => ?_,
      hcut.isTurn_pair hap hN hstr hP (hmemP i a.succ) hflip he hdiff.symm hmark⟩
    show (P i a.castSucc).1.2 ≠ _
    rw [he]
    exact hmark j


variable {k₀ : Type w} [Field k₀] [IsAlgClosed k₀] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k₀ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k₀ C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k₀ C]
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}

open Classical in
/-- **The bands along the two arcs differ by the twist.**  The colour `Y` of the disc in the
outer circle has the twist `t`; on the image of the operator of the cylinder the functional of a
band along the wound arc is `t⁻¹` times that of the band of the same shape along the straight
one, when the map of spines keeps labels which agree along the two. -/
theorem IsTwistOrdered.bandFunctional_eq_mul (hord : IsTwistOrdered p hN φ v)
    (e : κ ≃ Fin 2) (hq : ∀ x, q x = annulusLoops (e x) 0)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t))
    (hends : ∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
      γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0))
    (hcut : IsCutThrough U annulusLoops γ (n + 1) φ v)
    (hstr : IsStraight U.triangulation p)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
    (hdim : PivotalCategoryB.categoryDim k₀ (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (r : {r : TensorCat.SimpleClass C → k₀ //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (TensorCat.SimpleClass.dual k₀ i) = r.1 i)
    {ρ₀ ρ₁ : Fin U.triangulation.numVertices → ℕ} (hρ₁ : Function.Injective ρ₁)
    (hlabφ : ∀ m, ρ₁ (φ m) = ρ₀ (φ m)) (hlabv : ∀ a ≤ n + 1, ρ₁ (v 1 a) = ρ₀ (v 0 a))
    (Y : κ → Center C) {t : k₀} (ht : t ≠ 0)
    (hty : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app
      (Y (e.symm 0) : DrinfeldCenter C) = t • 𝟙 _)
    {Rm : Type} [Finite Rm] [Fintype κ] {Sh : BandShape C Rm κ}
    {j : Rm → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    {g : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
      U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hg : IsSpineMap U.closure.toMap (range Sum.inl) (spineEdges U φ v {0})
      U.closure.toMap (range Sum.inl) (spineEdges U φ v {1}) g)
    (hlabel : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ spineEdges U φ v {0} → ρ₁ (g d).1.1 = ρ₀ d.1.1 ∧ ρ₁ (g d).1.2 = ρ₀ d.1.2)
    (h₀ : IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base (U.closure.colours Y)
      (spineEdges U φ v {0}) j fun i => Sum.inr i)
    (hs₀ : h₀.cutRim.IsCutSphere k₀ C U.closure.orientation U.closure.base)
    (h₁ : IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base (U.closure.colours Y)
      (spineEdges U φ v {1}) (g ∘ j) fun i => Sum.inr i)
    (hs₁ : h₁.cutRim.IsCutSphere k₀ C U.closure.orientation U.closure.base)
    (gr : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k₀] k₀)
    (w : k₀) {x : U.closure.space k₀ Y}
    (hx : x ∈ LinearMap.range (U.closure.projector k₀ Y r)) :
    h₁.bandFunctional hs₁ gr θ r.1 w x = t⁻¹ * h₀.bandFunctional hs₀ gr θ r.1 w x := by
  have hN0 : 0 < n + 1 := n.succ_pos
  have hap := isApart_twist hγ hends hN0 hcut
  obtain ⟨P, hPv, hT⟩ := hord.exists_twistTurns hcut hap hstr hP
  obtain ⟨-, hsp⟩ := isSphereSpine_twist e hγ hends hN hcut 0
  obtain ⟨b₀⟩ := h₀.cutRim.nonempty_of_spine
    (show IsSphereSpine U.closure.toMap {f | U.closure.colours Y f = none} _ by
      rwa [setOf_colours_eq_none])
  have hset := setOf_colours_eq_none U.closure Y
  have hfull : IsFullSpine U.closure.toMap {f | U.closure.colours Y f = none}
      (spineEdges U φ v Finset.univ) := by
    rw [hset]
    exact hcut.isFullSpine hap hN
  -- the marked points
  have hmark : ∀ i : κ, U.marked i = φ (finProdFinEquiv (e i, (0 : Fin (n + 1)))) := fun i =>
    hcut.marked_eq hN0 (hq i)
  have hvert₀ : (P 0 0).1.1 = φ (finProdFinEquiv (1, (0 : Fin (n + 1)))) := by
    rw [(hPv 0).1, Fin.rev_zero, show stepSucc (Fin.last n) = (0 : Fin (n + 1)) from
      Fin.ext (Nat.mod_self _)]
  have hvert₁ : (P 1 0).1.1 = φ (finProdFinEquiv (0, (0 : Fin (n + 1)))) := by rw [(hPv 0).2.1]
  -- the spines of one arc among the four paths
  have hsub : ∀ (i : Fin 2) (x : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
      U.closure.toMap.edge x ∈ spineEdges U φ v {i} ↔
        ∃ i', i' ≠ (![3, 2] i : Fin 4) ∧ ∃ a, x = P i' a ∨ x = U.closure.toMap.flip (P i' a) := by
    intro i x
    show x.edge ∈ _ ↔ _
    rw [edge_mem_spineEdges]
    constructor
    · rintro (⟨j, a, h⟩ | ⟨i', hi', a, ha, h⟩)
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact ⟨1, by fin_cases i <;> decide, a, h.imp
            (fun h => Subtype.ext (h.trans (hPv a).2.1.symm))
            fun h => Subtype.ext (h.trans (congrArg Prod.swap (hPv a).2.1).symm)⟩
        · refine ⟨0, by fin_cases i <;> decide, a.rev, h.symm.imp (fun h => Subtype.ext
            (h.trans ?_)) fun h => Subtype.ext (h.trans ?_)⟩
          · rw [(hPv a.rev).1, Fin.rev_rev]
          · refine Eq.trans ?_ (congrArg Prod.swap (hPv a.rev).1).symm
            rw [Fin.rev_rev, Prod.swap_prod_mk]
      · obtain rfl := Finset.mem_singleton.1 hi'
        obtain rfl | rfl : i' = 0 ∨ i' = 1 := by fin_cases i' <;> simp
        · exact ⟨2, by decide, ⟨a, ha⟩, h.imp
            (fun h => Subtype.ext (h.trans (hPv ⟨a, ha⟩).2.2.1.symm))
            fun h => Subtype.ext (h.trans (congrArg Prod.swap (hPv ⟨a, ha⟩).2.2.1).symm)⟩
        · exact ⟨3, by decide, ⟨a, ha⟩, h.imp
            (fun h => Subtype.ext (h.trans (hPv ⟨a, ha⟩).2.2.2.symm))
            fun h => Subtype.ext (h.trans (congrArg Prod.swap (hPv ⟨a, ha⟩).2.2.2).symm)⟩
    · rintro ⟨i', hi', a, h⟩
      have h' : x.1 = (P i' a).1 ∨ x.1 = (P i' a).1.swap :=
        h.imp (congrArg Subtype.val) (congrArg Subtype.val)
      obtain rfl | rfl | rfl | rfl : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 := by
        fin_cases i' <;> simp
      · rw [(hPv a).1, Prod.swap_prod_mk] at h'
        exact Or.inl ⟨1, a.rev, h'.symm⟩
      · rw [(hPv a).2.1, Prod.swap_prod_mk] at h'
        exact Or.inl ⟨0, a, h'⟩
      · rw [(hPv a).2.2.1, Prod.swap_prod_mk] at h'
        exact Or.inr ⟨0, by fin_cases i <;> simp at hi' ⊢, a, a.2, h'⟩
      · rw [(hPv a).2.2.2, Prod.swap_prod_mk] at h'
        exact Or.inr ⟨1, by fin_cases i <;> simp at hi' ⊢, a, a.2, h'⟩
  -- the map keeps the circles and carries the straight arc to the wound one
  have hgp : ∀ a, g (P 0 a) = P 0 a ∧ g (P 1 a) = P 1 a ∧ g (P 2 a) = P 3 a := fun a => by
    have key : ∀ i i', i ≠ (3 : Fin 4) → ρ₁ (P i' a).1.1 = ρ₀ (P i a).1.1 →
        ρ₁ (P i' a).1.2 = ρ₀ (P i a).1.2 → g (P i a) = P i' a := fun i i' hi e₁ e₂ => by
      obtain ⟨k₁, k₂⟩ := hlabel (P i a) ((hsub 0 (P i a)).2 ⟨i, hi, a, Or.inl rfl⟩)
      exact Subtype.ext (Prod.ext (hρ₁ (k₁.trans e₁.symm)) (hρ₁ (k₂.trans e₂.symm)))
    obtain ⟨p₀, p₁, p₂, p₃⟩ := hPv a
    exact ⟨key 0 0 (by decide) (by rw [p₀, hlabφ]) (by rw [p₀, hlabφ]),
      key 1 1 (by decide) (by rw [p₁, hlabφ]) (by rw [p₁, hlabφ]),
      key 2 3 (by decide) (by rw [p₂, p₃]; exact hlabv a a.2.le)
        (by rw [p₂, p₃]; exact hlabv (a + 1) a.2)⟩
  -- the disc behind the outer circle
  have hface : U.closure.toMap.face (U.closure.toMap.flip (P 1 (Fin.last n))) =
      Sum.inr (e.symm 0) := by
    set d := U.closure.toMap.flip (P 1 (Fin.last n))
    have hd : d.1 = (φ (finProdFinEquiv (0, stepSucc (Fin.last n))),
        φ (finProdFinEquiv (0, Fin.last n))) := congrArg Prod.swap (hPv (Fin.last n)).2.1
    obtain ⟨i, hi⟩ := (hcut.not_discOnLeft isCircleLoops_annulusLoops hN
      (fun hl => by simpa using ((hord.discOnLeft_iff hN hcut hap hstr hP 0).1 hl))
      (Fin.last n)).1 d hd
    have hv : d.1.1 = (U.closure.discBase (e.symm 0)).1.1 := by
      rw [hd, U.closure.vert_discBase, hmark, e.apply_symm_apply]
      exact congrArg (fun a => φ (finProdFinEquiv (0, a))) (Fin.ext (Nat.mod_self _))
    have hdb := U.closure.disc_vertex_inj d _ i (e.symm 0) hi (U.closure.face_discBase _) hv
    exact (congrArg U.closure.face hdb).trans (U.closure.face_discBase _)
  refine hT.bandFunctional_eq_mul hdim hθ r hr hfull (fun d hd => ?_) hsp.component_eq
    hsp.eulerChar (fun a b ha hb => ?_) (fun f hf => ?_) (hsub 0) (hsub 1)
    (hset.symm ▸ hg) hgp h₀ hs₀ h₁ hs₁ (b₀ := b₀) (fun e' => (g (j b₀)).2.1 e') ?_ gr θ w hx
  · rcases hf : U.closure.toMap.face d with t | i
    · rfl
    · exact absurd (edge_mem_spineEdges.2 (Or.inl (hcut.exists_step_of_onCircles
        isCircleLoops_annulusLoops hN0 ((onCircles_pair_iff d).2 (Or.inl ⟨i, hf⟩))))) hd
  · -- every point of the spine is joined to the inner marked point along one arc
    have hle : ∀ i, spineEdges U φ v {i} ⊆ spineEdges U φ v Finset.univ :=
      fun i e' ⟨d, hd, h⟩ => ⟨d, hd, h.imp_right fun ⟨i', _, a, ha, h⟩ =>
        ⟨i', Finset.mem_univ _, a, ha, h⟩⟩
    have hto : ∀ a, OnSpine U.closure.toMap (spineEdges U φ v Finset.univ) a →
        ∃ i, OnSpine U.closure.toMap (spineEdges U φ v {i}) a := fun a ha => by
      rcases (hcut.onSpine_iff hap hN a).1 ha with ⟨m, rfl⟩ | ⟨i, -, b, hb0, hb, rfl⟩
      · exact ⟨0, (hcut.onSpine_iff hap hN _).2 (Or.inl (mem_range_self m))⟩
      · exact ⟨i, (hcut.onSpine_iff hap hN _).2
          (Or.inr ⟨i, Finset.mem_singleton_self _, b, hb0, hb, rfl⟩)⟩
    obtain ⟨i, hi⟩ := hto a ha
    obtain ⟨i', hi'⟩ := hto b hb
    have hz : ∀ i, OnSpine U.closure.toMap (spineEdges U φ v {i})
        (φ (finProdFinEquiv (1, (0 : Fin (n + 1))))) := fun i =>
      (hcut.onSpine_iff hap hN _).2 (Or.inl (mem_range_self _))
    exact (Relation.ReflTransGen.mono (fun _ _ ⟨d, hd, h⟩ => ⟨d, hle i hd, h⟩) _ _
        ((isSphereSpine_twist e hγ hends hN hcut i).2.joined _ _ hi (hz i))).trans
      (Relation.ReflTransGen.mono (fun _ _ ⟨d, hd, h⟩ => ⟨d, hle i' hd, h⟩) _ _
        ((isSphereSpine_twist e hγ hends hN hcut i').2.joined _ _ (hz i') hi'))
  · rcases f with t | i
    · exact absurd rfl hf
    · show (U.closure.discBase i).1.1 = (P 0 0).1.1 ∨ (U.closure.discBase i).1.1 = (P 1 0).1.1
      rw [U.closure.vert_discBase, hmark, hvert₀, hvert₁]
      obtain h | h : e i = 0 ∨ e i = 1 :=
        (Fin.forall_fin_two (p := fun x => x = 0 ∨ x = 1)).2 ⟨Or.inl rfl, Or.inr rfl⟩ (e i)
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h])
  · rw [hface]
    exact inv_app_treeColour_leftDual _ ht hty

end ShortProofs.TuraevViroExtended
