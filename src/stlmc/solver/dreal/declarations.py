"""Declaration discovery on the original, unsimplified dReal query."""

from functools import cached_property

from ...constraints.analysis import get_vars
from ...constraints.constraints import And, Eq, Geq, Gt, Leq, Lt
from ...constraints.encoding_helpers import clause


class SharedDeclarations:
    """Analyze the fixed first conjunct only when a batch is submitted."""

    def __init__(self, formula):
        self.formula = formula

    @cached_property
    def inputs(self):
        return get_vars(self.formula), clause(self.formula)


def declaration_inputs(formula, shared=None):
    """Return variables and range atoms in the original traversals' order."""
    if (shared is not None and isinstance(formula, And) and formula.children
            and formula.children[0] is shared.formula):
        # Mirror get_vars(And) and clause(And) exactly. Equal atoms can have
        # different range flags, so filter only after merging the full sets.
        fixed_vars, fixed_atoms = shared.inputs
        variables = set().union(fixed_vars)
        atoms = set()
        atoms.update(fixed_atoms)
        for child in formula.children[1:]:
            variables = variables.union(get_vars(child))
            atoms.update(clause(child))
    else:
        variables = get_vars(formula)
        atoms = clause(formula)

    ranges = [
        atom for atom in atoms
        if isinstance(atom, (Eq, Lt, Leq, Gt, Geq)) and atom.is_range
    ]
    return variables, ranges
