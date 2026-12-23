import Canon.FusionTheory.Basic.Sanity
import Canon.Lemmas.Anyon.FSymbol
import Canon.Lemmas.FSymbol.Normalized
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.Links3.FusionCategory.Antiparticle
import Canon.Lemmas.Links3.FusionCategory.FSymbolSystem
import Canon.Lemmas.Links3.FusionCategory.SixjSymbols
import Canon.Published3.FusionCategory.FSymbolSystem
import Canon.Published3.FusionCategory.PointedFSymbols

/-!
# Tests for systems of F-symbols

* The inverse F-symbols are determined by the rest of the system.
* The F-symbols with the vacuum in any of the three places are `1`, and for the group of order two
  the square of the F-symbol of three particles is `1`.
* Every label has exactly one antiparticle. There is a system for each finite group, but none for an
  idempotent label.
* Over a field a system of F-symbols is a system `SixjSymbols` without multiplicities.
* Over the complex numbers the pentagon equation is `Anyon.Pentagon`, and a system with unitary
  F-matrices is a `FusionTheory`.
* The F-symbols of the Fibonacci particle are an example.
-/

namespace Published3.FSymbolSystemSanity

universe v u

/-- The inverse F-symbols are determined by the fusion rules and the F-symbols. -/
theorem FInv_eq_of_F_eq {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]
    (T T' : FSymbolSystem k S) (hN : T.N = T'.N) (hF : T.F = T'.F) : T.FInv = T'.FInv := by
  have h1 : T.vacuum = T'.vacuum :=
    (T'.vacuum_right T.vacuum T'.vacuum).1 (hN ▸ (T.vacuum_left T'.vacuum T'.vacuum).2 rfl)
  rw [FSymbolSystem.eq_of_F_eq hN h1 hF]

section Field

variable {k : Type v} [Field k] {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem k S)

/-- The F-symbols with the vacuum in one of the three places are `1`. -/
theorem F_vacuum {a b c : S} (h : T.N a b c) :
    T.F T.vacuum a b c a c = 1 ∧ T.F a T.vacuum b c a b = 1 ∧ T.F a b T.vacuum c c b = 1 := by
  obtain ⟨hs, hp, hi, hn, hl, hr⟩ := T.coherent
  exact ⟨hn.left_unit hp hs hi hl h, hn a b c h, hn.right_unit hp hs hi hr h⟩

/-- With the fusion rules of the group of order two, the F-symbol of three non-trivial particles
has the square `1`. -/
theorem F_sq_eq_one (T : FSymbolSystem k (Fin 2)) (hN : ∀ a b c, T.N a b c ↔ c = a + b) :
    T.F 1 1 1 1 0 0 ^ 2 = 1 := by
  have h0 : T.vacuum = 0 := by
    have := (hN T.vacuum 0 0).1 ((T.vacuum_left 0 0).2 rfl)
    rw [add_zero] at this
    exact this.symm
  have h := T.pentagon 1 1 1 1 0 0 1 0 1
  have h1 := F_vacuum T (a := 1) (b := 1) (c := 0) ((hN _ _ _).2 (by decide))
  rw [h0] at h1
  have h2 : T.F 1 1 1 1 0 1 = 0 := by
    by_contra hne
    exact absurd ((hN _ _ _).1 (T.F_support _ _ _ _ _ _ hne).2.2.1) (by decide)
  rw [Fin.sum_univ_two, h1.1, h1.2.2, h1.2.1, h2] at h
  simpa [sq] using h.symm

/-- Every label has exactly one antiparticle, which is the only label whose product with the given
one contains the vacuum. The antiparticle of the antiparticle is the label again, and the vacuum is
its own antiparticle. -/
theorem exists_dual : ∃ dual : S → S, (∀ a b, T.N a b T.vacuum ↔ b = dual a) ∧
    Function.Involutive dual ∧ dual T.vacuum = T.vacuum := by
  obtain ⟨dual, h1, h2, -⟩ := T.exists_dual
  exact ⟨dual, h1, h2, ((h1 _ _).1 ((T.vacuum_left _ _).2 rfl)).symm⟩

/-- A label `1`, other than the vacuum `0`, whose product with itself is the label `1` alone has no
antiparticle, and so there are no F-symbols for these rules. -/
theorem not_exists_idempotent :
    ¬ ∃ T : FSymbolSystem k (Fin 2), ∀ a b c, T.N a b c ↔ c = max a b := by
  rintro ⟨T, hN⟩
  obtain ⟨dual, h1, -⟩ := exists_dual T
  have h0 : T.vacuum = 0 :=
    ((hN _ _ _).1 ((T.vacuum_left 0 0).2 rfl)).trans (max_eq_left (Fin.zero_le _)) |>.symm
  have h2 := (hN 1 (dual 1) 0).1 (h0 ▸ (h1 1 (dual 1)).2 rfl)
  exact (by decide : ∀ x : Fin 2, 0 ≠ max 1 x) _ h2

/-- The multiplication of every finite group is the fusion rule of a system. The antiparticle of a
label is its inverse, in general another label. -/
theorem exists_group (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    ∃ T : FSymbolSystem k G, ∀ a b c, T.N a b c ↔ c = a * b :=
  ⟨pointedFSymbolSystem 1 ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩, fun _ _ _ => eq_comm⟩

/-- Over a field a system of F-symbols is a system of 6j-symbols without multiplicities: the
splittings of `c` into `a` and `b` have one basis vector if the fusion rules allow them, and none if
they do not. -/
theorem exists_sixjSymbols :
    ∃ D : SixjSymbols k S, D.one = T.vacuum ∧
      (∀ a b c, Subsingleton (D.V a b c) ∧ (Nonempty (D.V a b c) ↔ T.N a b c)) ∧
      ∀ a b c d e f (x : D.V a b e) (y : D.V e c d) (z : D.V a f d) (w : D.V b c f),
        D.F a b c d ⟨e, x, y⟩ ⟨f, z, w⟩ = T.F a b c d e f :=
  ⟨T.sixjSymbols, rfl, fun a b c => ⟨inferInstanceAs (Subsingleton (PLift (T.N a b c))),
    ⟨fun ⟨x⟩ => x.down, fun h => ⟨⟨h⟩⟩⟩⟩, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

end Field

/-! ### The complex numbers -/

section Complex

variable {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem ℂ S)

/-- Over the complex numbers the pentagon equation is the one of `Anyon.Pentagon`. -/
theorem anyonPentagon : Anyon.Pentagon T.N T.F :=
  (Anyon.pentagon_iff_fSymbol_pentagon T.F_support).2 T.coherent.2.1

/-- A system whose F-matrices are unitary is a fusion theory without multiplicities. -/
noncomputable def fusionTheory
    (hU : ∀ a b c d e f, T.FInv a b c d f e = star (T.F a b c d e f)) : FusionTheory S :=
  have hd := T.exists_dual.choose_spec
  FusionTheory.BasicTest.ofMultiplicityFree T.N T.F T.vacuum T.exists_dual.choose
    (fun a => (T.vacuum_right a a).2 rfl) (fun a => (T.vacuum_left a a).2 rfl)
    (fun a => (hd.1 _ _).2 rfl) (fun a => (hd.1 _ _).2 (hd.2.1 a).symm)
    (fun a b h => (T.vacuum_right a b).1 h) (fun a b h => (T.vacuum_left a b).1 h)
    (fun a b c u e e' h1 h2 _ _ => by
      have h := T.F_mul_FInv a b c u e e'
      rw [if_congr (and_iff_left ⟨h1, h2⟩) rfl rfl] at h
      rw [← h]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs with hf
      · rw [hU]
      · rw [T.coherent.1.eq_zero fun h' => hf ⟨h'.2.2.2, h'.2.2.1⟩, zero_mul])
    (fun a b c u f f' h1 h2 _ _ => by
      have h := T.FInv_mul_F a b c u f f'
      rw [if_congr (and_iff_left ⟨h2, h1⟩) rfl rfl] at h
      rw [← h]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with he
      · rw [hU]
      · rw [T.coherent.1.eq_zero (x := e) (y := f') fun h' => he ⟨h'.1, h'.2.1⟩, mul_zero])
    T.triangle (anyonPentagon T) hd.2.2

/-- The F-symbols of this fusion theory are those of the system. -/
theorem fusionTheory_F (hU : ∀ a b c d e f, T.FInv a b c d f e = star (T.F a b c d e f))
    {a b c d e f : S} (h1 : T.N a b e) (h2 : T.N e c d) (h3 : T.N a f d) (h4 : T.N b c f) :
    (fusionTheory T hU).F a b c d ⟨e, ⟨h1⟩, ⟨h2⟩⟩ ⟨f, ⟨h3⟩, ⟨h4⟩⟩ = T.F a b c d e f :=
  rfl

end Complex

/-! ### The Fibonacci particle -/

section Fibonacci

open FSymbol.Fibonacci

variable {k : Type v} [Field k] (d : Datum k)

/-- The system of the Fibonacci particle `1` with the vacuum `0`. -/
def fibonacci : FSymbolSystem k (Fin 2) where
  N := fusion
  vacuum := 0
  F := FSymbol.Fibonacci.fSymbol d.a d.b
  FInv := FSymbol.Fibonacci.fSymbolInv d.a d.b
  vacuum_left := d.coherent.2.2.2.2.1
  vacuum_right := d.coherent.2.2.2.2.2
  F_support := d.coherent.1
  FInv_support a b c d' f e h := d.coherent.1 a b c d' e f h
  F_mul_FInv := d.coherent.2.2.1.1
  FInv_mul_F := d.coherent.2.2.1.2
  triangle := d.coherent.2.2.2.1
  pentagon a b c d' e f g l k := d.coherent.2.1 a b c d' e f g l k
  exists_antiparticle a := ⟨a, by
    fin_cases a <;> simp [FSymbol.Fibonacci.fSymbol, fusion, d.a_ne_zero]⟩

-- inhabitant: Published3.FSymbolSystem fibonacci

/-- The Fibonacci rules have F-symbols for each solution `a` of `a² + a = 1` with a square root. -/
theorem exists_fibonacci :
    ∃ T : FSymbolSystem k (Fin 2), T.N = fusion ∧ T.F = FSymbol.Fibonacci.fSymbol d.a d.b :=
  ⟨fibonacci d, rfl, rfl⟩

/-- For three Fibonacci particles with a total charge of the same kind the F-matrix has the entries
`a`, `b`, `b` and `-a` with `b² = a` and `a² + a = 1`. -/
theorem fibonacci_F :
    ((fibonacci d).F 1 1 1 1 0 0 = d.a ∧ (fibonacci d).F 1 1 1 1 0 1 = d.b ∧
      (fibonacci d).F 1 1 1 1 1 0 = d.b ∧ (fibonacci d).F 1 1 1 1 1 1 = -d.a) ∧
      d.b ^ 2 = d.a ∧ d.a ^ 2 + d.a = 1 := by
  refine ⟨?_, by rw [sq, d.b_mul_self], by rw [sq, d.a_mul_self_add]⟩
  simp [fibonacci, FSymbol.Fibonacci.fSymbol, fusion]

end Fibonacci

end Published3.FSymbolSystemSanity
