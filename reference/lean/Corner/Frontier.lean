import Corner.Dots

/-! B.4 as printed. The loop can drop points already recorded.
The calculation in DotTest retains repetitions instead. This file
proves the two policies count the very same lattice points. -/
namespace Corner
open Ant

def rounds (d : Finset Cell) : Nat → Finset Cell × Finset Cell
  | 0 => (∅,d.image f)
  | n+1 =>
    let (seen,next) := rounds d n
    let seen' := seen ∪ next
    (seen', next.image f \ seen')

def ByRound (d : Finset Cell) (n : Nat) (z : Cell) :=
  ∃ q ∈ d, ∃ j : Nat, j < n ∧ z = f^[j+1] q

/-- For any finite input, after n rounds the pair is exactly the set
already seen and the next positive layer minus all those points. -/
theorem frontier (d : Finset Cell) (n : Nat) :
    (∀ z, z ∈ (rounds d n).1 ↔ ByRound d n z) ∧
    (∀ z, z ∈ (rounds d n).2 ↔
      (∃ q ∈ d, z = f^[n+1] q) ∧ z ∉ (rounds d n).1) := by
  induction n with
  | zero =>
    constructor
    · intro z; simp [rounds,ByRound]
    · intro z; simp [rounds,eq_comm]
  | succ n ih =>
    have step (z : Cell) :
        z ∈ (rounds d n).1 ∪ (rounds d n).2 ↔ ByRound d (n+1) z := by
      rw [Finset.mem_union,ih.2]
      constructor
      · rintro (h|⟨⟨q,hq,e⟩,_⟩)
        · obtain ⟨q,hq,j,hj,e⟩ := (ih.1 _).mp h
          exact ⟨q,hq,j,by omega,e⟩
        · exact ⟨q,hq,n,by omega,e⟩
      · rintro ⟨q,hq,j,hj,e⟩
        by_cases a : z ∈ (rounds d n).1
        · exact Or.inl a
        · have eq : j = n := by
            by_contra g
            exact a ((ih.1 _).mpr ⟨q,hq,j,by omega,e⟩)
          subst j
          exact Or.inr ⟨⟨q,hq,e⟩,a⟩
    simp only [rounds]
    refine ⟨step, ?_⟩
    intro z
    rw [Finset.mem_sdiff,Finset.mem_image]
    constructor
    · rintro ⟨⟨y,h,rfl⟩,g⟩
      obtain ⟨⟨q,hq,rfl⟩,_⟩ := (ih.2 _).mp h
      exact ⟨⟨q,hq,(Function.iterate_succ_apply' f _ q).symm⟩,g⟩
    · rintro ⟨⟨q,hq,e⟩,g⟩
      rw [Function.iterate_succ_apply'] at e
      refine ⟨⟨f^[n+1] q,(ih.2 _).mpr ⟨⟨q,hq,rfl⟩,?_⟩,e.symm⟩,g⟩
      intro prev
      obtain ⟨u,hu,j,hj,eq⟩ := (ih.1 _).mp prev
      apply g
      apply (step z).mpr
      refine ⟨u,hu,j+1,by omega,?_⟩
      rw [e,eq,Function.iterate_succ_apply' f (j+1)]

attribute [local irreducible] D dots rounds

/-- After at most eighteen iterations the printed loop has precisely
the counted set and its next frontier is empty. An empty frontier is stable. -/
theorem terminates : rounds D 18 = (dots,∅) := by
  have hi := frontier D 18
  have seen : (rounds D 18).1 = dots := by
    apply Finset.ext
    intro z
    rw [hi.1,short_chain,ByRound]
  have empty : (rounds D 18).2 = ∅ := by
    apply Finset.ext
    intro z
    rw [hi.2,seen]
    refine ⟨?_,fun h => by simp at h⟩
    rintro ⟨⟨q,hq,e⟩,g⟩
    exact (g ((exact_dots _).mpr ⟨q,hq,18,e⟩)).elim
  exact Prod.ext seen empty

/-- If the loop happened to stop sooner, further iterations would
leave precisely the same first component. -/
theorem stable (d : Finset Cell) (n : Nat) (h : (rounds d n).2 = ∅) :
    rounds d (n+1) = rounds d n := by
  rw [rounds]
  simp [h]
  exact Prod.ext rfl h.symm

#print axioms frontier
#print axioms terminates
#print axioms stable
end Corner
