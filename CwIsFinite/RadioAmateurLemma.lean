-- Radio amateur lemma: a digital mode QSO can be parsed with a finite state automaton
--
import CwIsFinite.DFA

/-- The radio amateur lemma states that a digital mode QSO can be parsed with a finite state automaton. --/
def radioAmateurLemma {α : Type} (dfa : DFA α) (qso : List (List α)) : Prop :=
  ∀ qso' : List α, qso' ∈ qso → ∀ state : dfa.State,
  ∀ symbol : α, symbol ∈ qso' → dfa.transition state symbol ∈ dfa.states

/-- The radio amateur lemma holds for any DFA over any symbol alphabet and QSO trace. --/
theorem radioAmateurLemma_holds {α : Type} (dfa : DFA α) (qso : List (List α)) :
  radioAmateurLemma dfa qso :=
  by
    intro qso'
    intro qso'_in_qso
    intro state
    intro symbol
    intro symbol_in_qso'
    exact dfa.states_complete (dfa.transition state symbol)
