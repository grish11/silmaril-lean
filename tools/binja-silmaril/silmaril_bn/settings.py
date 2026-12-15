"""Read executable choices only from Binary Ninja's user settings."""

from binaryninja import SettingsScope


def executable_setting(settings, key):
    # Do not give the API a BinaryView: project and BNDB settings are input.
    user = SettingsScope.SettingsUserScope
    value, scope = settings.get_string_with_scope(key, scope=user)
    return value if scope == user else ""
